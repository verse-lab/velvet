import Velvet.Core.FreerMonad.Loop
import Velvet.Core.Partial
import Velvet.Core.Ghost

/-!
# Effectful: Minimal, Trace-Verified Algebraic Effects & IO for Velvet

Four concepts:
1. `EffectSpec Op Ev`: an effect signature `Op : Type → Type`, logged events `Ev`, and the
   interface contract (`pre` required of the caller, `post` guaranteed of the reply) over `List Ev`.
2. `EffectfulProg spec`: a plain, unindexed `FreerMonad` program over `spec` (using `StateT (List Ev) Option`,
   with standard Velvet `requires` / `ensures` and a single `signals False` or `signals True`).
3. `Maintaining inv spec`: a phantom-indexed alias for `EffectfulProg spec` (definitionally the same
   program type — zero runtime overhead or conversion!) whose `WP` enforces per-step trace invariant `inv`
   after every `call`, yielding `Always inv` for finite and infinite runs. `Every P` states a per-event rule
   directly over traces.
4. `Handler m spec`: an interpreter for `spec` in any base monad `m` (`IO`, `Option`, `ExceptT`, …)
   proving `pre → post`, with generic `adequate` / `run_sound` plus `runIO_sound` / `runIO_total`.
-/

open Std.WP Lean.Order WPPartial

namespace Effectful

/-! ## 1. Lean's `IO` as a `WPMonad` / `WPPartial` -/

private instance instLawfulEST (ε σ : Type) : LawfulMonad (EST ε σ) := .mk'
  (id_map := fun x => by funext s; show EST.bind x (fun a => EST.pure (id a)) s = x s
                         simp only [EST.bind, EST.pure]; split <;> simp_all)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by funext s; show EST.bind (EST.bind x f) g s = EST.bind x (fun a => EST.bind (f a) g) s
                                 simp only [EST.bind]; cases x s <;> rfl)

instance : LawfulMonad IO := inferInstanceAs (LawfulMonad (EST IO.Error IO.RealWorld))

def ioOutPost {α : Type} (post : α → Prop) (epost : (IO.Error → Prop) × Prop) :
    EST.Out IO.Error IO.RealWorld α → Prop
  | .ok a _ => post a
  | .error e _ => epost.1 e ∨ (e = Classical.ofNonempty ∧ epost.2)

instance instWPIO {α : Type} : WP (IO α) α Prop ((IO.Error → Prop) × Prop) where
  wpTrans x := ⟨fun post epost => ∀ w, ioOutPost post epost (x w)⟩
  wp_trans_monotone x post post' epost epost' he hp h w := by
    have := h w; revert this
    cases x w with
    | ok a _ => exact hp a
    | error e _ => exact fun h => h.imp (he.1 e) fun ⟨h₁, h₂⟩ => ⟨h₁, he.2 h₂⟩

instance instWPMonadIO : WPMonad IO Prop ((IO.Error → Prop) × Prop) where
  toWP _ := inferInstance
  pure_le_wp_pure _ _ _ h _ := h
  bind_le_wp_bind x f post epost h w := by
    have := h w
    show ioOutPost post epost (EST.bind x f w)
    unfold EST.bind; revert this
    cases x w with
    | ok a w' => exact fun h => h w'
    | error e _ => exact id

private theorem est_csup_eq_of_ne {ε σ α : Type} [Nonempty ε] {c : EST ε σ α → Prop} (hc : chain c)
    {x : EST ε σ α} (hx : c x) {w : Void σ} (hne : x w ≠ EST.bot w) : CCPO.csup hc w = x w := by
  have h : FlatOrder.rel (b := EST.bot w) (x w) (CCPO.csup hc w) := le_csup hc hx w
  revert hne h; generalize x w = a; generalize CCPO.csup hc w = b; intro hne h
  cases h with | bot => exact absurd rfl hne | refl => rfl

private theorem est_csup_eq_bot {ε σ α : Type} [Nonempty ε] {c : EST ε σ α → Prop} (hc : chain c)
    {w : Void σ} (hall : ∀ x, c x → x w = EST.bot w) : CCPO.csup hc w = EST.bot w := by
  classical
  let u : EST ε σ α := fun w' => if w' = w then EST.bot w else CCPO.csup hc w'
  have hu : CCPO.csup hc ⊑ u := csup_le hc fun x hx w' => by
    show FlatOrder.rel (x w') (u w')
    by_cases hw : w' = w
    · subst hw; simp only [u, ite_true]; rw [hall x hx]; exact .refl
    · simp only [u, hw, ite_false]; exact le_csup hc hx w'
  have h : FlatOrder.rel (b := EST.bot w) (CCPO.csup hc w) (u w) := hu w
  simp only [u, ite_true] at h; revert h; generalize CCPO.csup hc w = b; intro h
  cases h <;> rfl

instance instWPPartialIO :
    WPPartial IO Prop ((IO.Error → Prop) × Prop) (fun _ => False, True)
      (fun E => E.1 Classical.ofNonempty ∨ E.2) where
  csup_lift {α} {c} hc hne Q E h w := by
    have hall : ∀ (x : IO α), c x → wp x Q E := fun x hx =>
      (iInf_le (fun (y : {y : IO α // c y}) => (wp y.val Q E : Prop)) ⟨x, hx⟩ : _ → _) h
    by_cases hex : ∃ (x : IO α), c x ∧ x w ≠ EST.bot (ε := IO.Error) w
    · obtain ⟨x, hx, hne'⟩ := hex
      rw [show CCPO.csup hc w = x w from est_csup_eq_of_ne (ε := IO.Error) hc hx hne']
      exact hall x hx w
    · have hb : ∀ (x : IO α), c x → x w = EST.bot (ε := IO.Error) w := fun x hx =>
        Classical.byContradiction fun hn => hex ⟨x, hx, hn⟩
      rw [show CCPO.csup hc w = EST.bot (ε := IO.Error) w from est_csup_eq_bot (ε := IO.Error) hc hb]
      obtain ⟨x, hx⟩ := hne
      have := hall x hx w; rw [hb x hx] at this; exact this
  wp_bot {α} Q E := by
    have hb : ∀ w, CCPO.csup (α := IO α) (c := fun _ => False) emptyChain w = EST.bot (ε := IO.Error) w :=
      fun w => est_csup_eq_bot (ε := IO.Error) emptyChain fun _ h => h.elim
    change (∀ w, ioOutPost Q E (CCPO.csup (α := IO α) (c := fun _ => False) emptyChain w)) = _
    apply propext; constructor
    · intro h; have := h (Classical.choice inferInstance); rw [hb] at this; exact this.imp id (·.2)
    · intro h w; rw [hb]; exact h.imp id fun h₂ => ⟨rfl, h₂⟩
  le_divergence_post _ _ := .inr trivial

theorem wp_tryCatch {α : Type} {x : IO α} {h : IO.Error → IO α} {Q : α → Prop}
    {E : (IO.Error → Prop) × Prop} (hx : ∀ a, Q a) (hh : ∀ e, wp (h e) Q E) :
    wp (tryCatch x h) Q E := fun w => by
  show ioOutPost Q E (EST.tryCatch x h w)
  unfold EST.tryCatch
  cases x w with
  | ok a _ => exact hx a
  | error e w' => exact hh e w'

/-- Wrap any `IO α` turning thrown `IO.Error`s into `Except.error`. -/
def attempt {α : Type} (x : IO α) : IO (Except String α) :=
  try .ok <$> x catch e => pure (.error (toString e))

theorem attempt_wp {α : Type} {x : IO α} {Q : Except String α → Prop} {E : (IO.Error → Prop) × Prop}
    (h : ∀ r, Q r) : wp (attempt x) Q E :=
  wp_tryCatch (fun r => h r) fun e => WPMonad.pure_le_wp_pure (m := IO) _ _ _ (h (.error (toString e)))

/-! ## 2. `EffectSpec`, `EffectfulProg`, and `Maintaining` -/

/-- An IO effect interface: operations `Op`, logged events `Ev`, and the OS/API contract
(`pre` required of the caller, `post` guaranteed of the reply) over `List Ev`. -/
structure EffectSpec (Op : Type → Type) (Ev : Type) where
  log  : ∀ {α : Type}, Op α → α → Ev
  pre  : List Ev → ∀ {α : Type}, Op α → Prop
  post : List Ev → ∀ {α : Type}, (o : Op α) → α → Prop

/-- Primitive effects of a trace-verified IO program. Completely unindexed: zero `Prop`s at runtime! -/
inductive EffectOp {Op : Type → Type} {Ev : Type} (I : EffectSpec Op Ev) : Type → Type 1 where
  | call {α : Type} (o : Op α) : EffectOp I α
  | snapshot : EffectOp I (Ghost (List Ev))

/-- Phantom-indexed effect operation: definitionally `EffectOp I α`, with a `WP` that enforces
per-step trace invariant `inv` after every `call`. Zero runtime overhead! -/
def MaintainingOp {Op : Type → Type} {Ev : Type} (_inv : List Ev → Prop) (I : EffectSpec Op Ev)
    (α : Type) : Type 1 :=
  EffectOp I α

/-- Executable, trace-verified IO program over `I` whose `WP` enforces per-step invariant `inv`
after every `call`. Definitionally `FreerMonad (EffectOp I)` (no runtime conversion!). -/
abbrev Maintaining {Op : Type → Type} {Ev : Type} (inv : List Ev → Prop) (I : EffectSpec Op Ev) :=
  FreerMonad (MaintainingOp inv I)

/-- Plain executable, trace-verified IO program over `I` (no per-step invariant; just standard
Velvet `requires` / `ensures` and a single `signals False` or `signals True`). -/
abbrev EffectfulProg {Op : Type → Type} {Ev : Type} (I : EffectSpec Op Ev) :=
  Maintaining (fun _ => True) I

/-- Specification model: plain `StateT (List Ev) Option`, with `Pred = List Ev → Prop` and
`EPred = Unit → Prop` (`signals False` = total, `signals True` = partial / may diverge). -/
abbrev TraceModel (Ev : Type) := StateT (List Ev) Option

private theorem himp_mono_right' {α : Type} [CompleteLattice α] {a b b' : α} (h : b ⊑ b') :
    (a ⇨ b) ⊑ (a ⇨ b') :=
  sup_le _ fun _ hx => le_sup _ (PartialOrder.rel_trans hx h)

private theorem ofProp_himp_le {α : Type} [CompleteLattice α] {p : Prop} (hp : p) (b : α) :
    (⌜p⌝ ⇨ b) ⊑ b :=
  sup_le _ fun x hx => PartialOrder.rel_trans
    (le_meet _ _ _ (PartialOrder.rel_trans (le_top x) (top_le_ofProp p hp)) PartialOrder.rel_refl) hx

private theorem iInf_eq_himp_le {α : Type} (x : α) (f : α → Prop) : (⨅ y, ⌜y = x⌝ ⇨ f y) ⊑ f x :=
  PartialOrder.rel_trans (iInf_le _ x) (ofProp_himp_le rfl _)

private theorem propMeetLeft {a b : Prop} (h : a ⊓ b) : a := (meet_le_left a b : a ⊓ b → a) h
private theorem propMeetRight {a b : Prop} (h : a ⊓ b) : b := (meet_le_right a b : a ⊓ b → b) h
private theorem propInfApply {ι : Type} {f : ι → Prop} (h : iInf f) (i : ι) : f i := (iInf_le f i : iInf f → f i) h
private theorem propHimpApply {p b : Prop} (h : (⌜p⌝ : Prop) ⇨ b) (hp : p) : b :=
  (ofProp_himp_le hp b : ((⌜p⌝ : Prop) ⇨ b) → b) h
private theorem propOfProp {p : Prop} (h : (⌜p⌝ : Prop)) : p := by simpa only [ofProp_prop_eq] using h
private theorem le_ofProp_pred {α : Type} [CompleteLattice α] {p : Prop} (hp : p) (x : α) :
    x ⊑ (⌜p⌝ : α) :=
  PartialOrder.rel_trans (le_top x) (top_le_ofProp p hp)

noncomputable instance instWPMaintainingOp {Op : Type → Type} {Ev : Type}
    {inv : List Ev → Prop} {I : EffectSpec Op Ev} {α : Type} :
    WP (MaintainingOp inv I α) α (List Ev → Prop) (Unit → Prop) where
  wpTrans (c : EffectOp I α) :=
    match c with
    | .call o => ⟨fun post _ h =>
        ⌜I.pre h o⌝ ⊓
        ⨅ r, ⌜I.post h o r⌝ ⇨ (⌜inv (h ++ [I.log o r])⌝ ⊓ post r (h ++ [I.log o r]))⟩
    | .snapshot => ⟨fun post _ h => post (Ghost.mk h) h⟩
  wp_trans_monotone (c : EffectOp I α) post post' _ _ _ hp h := by
    cases c with
    | call o =>
      exact meet_mono PartialOrder.rel_refl
        (le_iInf _ _ fun r => PartialOrder.rel_trans (iInf_le _ r)
          (himp_mono_right' (meet_mono PartialOrder.rel_refl (hp _ _))))
    | snapshot => exact hp _ _

noncomputable instance instWPMonadMaintaining {Op : Type → Type} {Ev : Type}
    {inv : List Ev → Prop} {I : EffectSpec Op Ev} :
    WPMonad (Maintaining inv I) (List Ev → Prop) (Unit → Prop) :=
  FreerMonad.wpMonadInst (m := TraceModel Ev)

/-- Issue a syscall `o` on interface `I`. Works in both `EffectfulProg I` and `Maintaining inv I`. -/
def call {Op : Type → Type} {Ev : Type} {inv : List Ev → Prop} {I : EffectSpec Op Ev} {α : Type}
    (o : Op α) : Maintaining inv I α :=
  .vis (EffectOp.call o : MaintainingOp inv I α) .ret

/-- Read the trace so far as a ghost value (erased at runtime). -/
def snapshot {Op : Type → Type} {Ev : Type} {inv : List Ev → Prop} {I : EffectSpec Op Ev} :
    Maintaining inv I (Ghost (List Ev)) :=
  .vis (EffectOp.snapshot : MaintainingOp inv I (Ghost (List Ev))) .ret

@[spec]
theorem call_spec {Op : Type → Type} {Ev : Type} {inv : List Ev → Prop} {I : EffectSpec Op Ev} {α : Type}
    (o : Op α) {post : α → List Ev → Prop} {epost : Unit → Prop} :
    Triple (call (inv := inv) (I := I) o)
      (fun h =>
        ⌜Named.mk `pre none (I.pre h o)⌝ ⊓
        ⨅ r, ⌜Named.mk `post none (I.post h o r)⌝ ⇨
          ⌜Named.mk `step_inv none (inv (h ++ [I.log o r]))⌝ ⊓
          ⨅ h', ⌜Named.mk `h_trace none (h' = h ++ [I.log o r])⌝ ⇨ post r h')
      post epost :=
  Triple.intro fun _ => meet_mono PartialOrder.rel_refl (le_iInf _ _ fun r =>
    PartialOrder.rel_trans (iInf_le _ r)
      (himp_mono_right' (meet_mono PartialOrder.rel_refl (iInf_eq_himp_le _ _))))

@[spec high]
theorem call_spec_plain {Op : Type → Type} {Ev : Type} {I : EffectSpec Op Ev} {α : Type}
    (o : Op α) {post : α → List Ev → Prop} {epost : Unit → Prop} :
    Triple (call (inv := fun _ => True) (I := I) o)
      (fun h =>
        ⌜Named.mk `pre none (I.pre h o)⌝ ⊓
        ⨅ r, ⌜Named.mk `post none (I.post h o r)⌝ ⇨
          ⨅ h', ⌜Named.mk `h_trace none (h' = h ++ [I.log o r])⌝ ⇨ post r h')
      post epost :=
  Triple.intro fun _ => meet_mono PartialOrder.rel_refl (le_iInf _ _ fun r =>
    PartialOrder.rel_trans (iInf_le _ r)
      (himp_mono_right' (le_meet _ _ _ (le_ofProp_pred trivial _) (iInf_eq_himp_le _ _))))

@[spec]
theorem snapshot_spec {Op : Type → Type} {Ev : Type} {inv : List Ev → Prop} {I : EffectSpec Op Ev}
    {post : Ghost (List Ev) → List Ev → Prop} {epost : Unit → Prop} :
    Triple (snapshot (inv := inv) (I := I)) (fun h => post (Ghost.mk h) h) post epost :=
  Triple.intro fun _ => PartialOrder.rel_refl

/-! ## 3. Per-Event Trace Rules (`Every`) and Per-Step Safety (`Always` + `Reaches`) -/

/-- Every event `e` in the trace satisfies `P h' e` given the history `h'` preceding `e`. -/
def Every {Ev : Type} (P : List Ev → Ev → Prop) (h : List Ev) : Prop :=
  ∀ h' e suf, h = h' ++ e :: suf → P h' e

@[simp, grind =] theorem Every.nil {Ev : Type} (P : List Ev → Ev → Prop) : Every P [] = True := by
  simp [Every]

@[simp, grind =] theorem Every.append {Ev : Type} (P : List Ev → Ev → Prop) (h : List Ev) (e : Ev) :
    Every P (h ++ [e]) = (Every P h ∧ P h e) := by
  apply propext; constructor
  · exact fun H => ⟨fun h' e' suf hh => H h' e' (suf ++ [e]) (by simp [hh]), H h e [] rfl⟩
  · intro ⟨H, he⟩ h' e' suf hh
    rcases List.eq_nil_or_concat suf with rfl | ⟨s, x, rfl⟩
    · obtain ⟨rfl, h2⟩ := List.append_inj' hh rfl; cases h2; exact he
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hh
      exact H h' e' s (List.append_inj' hh rfl).1

def iterNext {e : Type → Type 1} {α β : Type} (body : β → FreerMonad e (ForInStep β))
    (k : β → FreerMonad e α) : ForInStep β → FreerMonad e α
  | .yield b => .iter b body k
  | .done b => k b

def unfoldIter {e : Type → Type 1} {α β : Type} (init : β) (body : β → FreerMonad e (ForInStep β))
    (k : β → FreerMonad e α) : FreerMonad e α :=
  (body init).bind (iterNext body k)

private theorem wp_iter_le_unfold {Op : Type → Type} {Ev : Type} {inv : List Ev → Prop}
    {I : EffectSpec Op Ev} {α β : Type}
    (init : β) (body : β → Maintaining inv I (ForInStep β)) (k : β → Maintaining inv I α)
    (post : α → List Ev → Prop) (epost : Unit → Prop) :
    FreerMonad.wp (m := TraceModel Ev) (.iter init body k) post epost ⊑
      FreerMonad.wp (m := TraceModel Ev) (unfoldIter init body k) post epost := by
  have hbind : FreerMonad.wp (m := TraceModel Ev) (body init)
        (fun r => FreerMonad.wp (m := TraceModel Ev) (iterNext body k r) post epost) epost ⊑
      FreerMonad.wp (m := TraceModel Ev) (unfoldIter init body k) post epost :=
    (FreerMonad.wpMonadInst (m := TraceModel Ev)).bind_le_wp_bind (body init) (iterNext body k) post epost
  refine PartialOrder.rel_trans ?_ hbind
  have hpart : ∀ (loopInv : β → List Ev → Prop) (stepPost : β → ForInStep β → List Ev → Prop) (b : β),
      (∀ b, loopInv b ⊑ FreerMonad.wp (m := TraceModel Ev) (body b) (stepPost b) epost) →
      (∀ b b', stepPost b (.yield b') ⊑ loopInv b') →
      (∀ b b', stepPost b (.done b') ⊑ FreerMonad.wp (m := TraceModel Ev) (k b') post epost) →
      (∀ b, loopInv b ⊑ fun _ => epost ()) →
      loopInv b ⊑ FreerMonad.wp (m := TraceModel Ev) (.iter b body k) post epost := by
    intro loopInv stepPost b hbody hyield hdone hdiv
    simp only [FreerMonad.wp]
    apply le_join_of_le_left; apply le_iSup_of_le loopInv; apply le_iSup_of_le stepPost
    have top {p : Prop} (hp : p) : loopInv b ⊑ (⌜p⌝ : List Ev → Prop) :=
      PartialOrder.rel_trans (le_top _) (top_le_ofProp p hp)
    exact le_meet _ _ _ (le_meet _ _ _ (le_meet _ _ _ (le_meet _ _ _ (top hbody) PartialOrder.rel_refl)
      (top hyield)) (top hdone)) (top hdiv)
  have htot : ∀ (loopInv : ForInStep β → List Ev → Prop) (measure : β → Nat) (b : β),
      (∀ b, loopInv (.yield b) ⊑ FreerMonad.wp (m := TraceModel Ev) (body b)
        (fun | .yield b' => loopInv (.yield b') ⊓ ⌜measure b' < measure b⌝
             | .done b' => loopInv (.done b')) epost) →
      (∀ b, loopInv (.done b) ⊑ FreerMonad.wp (m := TraceModel Ev) (k b) post epost) →
      loopInv (.yield b) ⊑ FreerMonad.wp (m := TraceModel Ev) (.iter b body k) post epost := by
    intro loopInv measure b hbody hdone
    simp only [FreerMonad.wp]
    apply le_join_of_le_right; apply le_iSup_of_le loopInv; apply le_iSup_of_le measure
    have top {p : Prop} (hp : p) : loopInv (.yield b) ⊑ (⌜p⌝ : List Ev → Prop) :=
      PartialOrder.rel_trans (le_top _) (top_le_ofProp p hp)
    exact le_meet _ _ _ (le_meet _ _ _ (top hbody) PartialOrder.rel_refl) (top hdone)
  simp only [FreerMonad.wp]
  apply join_le
  · apply iSup_le; intro loopInv; apply iSup_le; intro stepPost
    apply ofProp_meet_le_right; intro hdiv; apply ofProp_meet_le_right; intro hdone
    apply ofProp_meet_le_right; intro hyield; apply ofProp_meet_le_left; intro hbody
    refine PartialOrder.rel_trans (hbody init) ?_
    apply FreerMonad.wp_monotone (m := TraceModel Ev) (body init) _ _ epost epost PartialOrder.rel_refl
    intro r; cases r with
    | done b' => exact hdone init b'
    | yield b' => exact PartialOrder.rel_trans (hyield init b') (hpart loopInv stepPost b' hbody hyield hdone hdiv)
  · apply iSup_le; intro loopInv; apply iSup_le; intro measure
    apply ofProp_meet_le_right; intro hdone; apply ofProp_meet_le_left; intro hbody
    refine PartialOrder.rel_trans (hbody init) ?_
    apply FreerMonad.wp_monotone (m := TraceModel Ev) (body init) _ _ epost epost PartialOrder.rel_refl
    intro r; cases r with
    | done b' => exact hdone b'
    | yield b' => exact PartialOrder.rel_trans (meet_le_left _ _) (htot loopInv measure b' hbody hdone)

section Safety
variable {Op : Type → Type} {Ev : Type} {I : EffectSpec Op Ev}

def AlwaysF (stepInv : List Ev → Prop) (R : (α : Type) → FreerMonad (EffectOp I) α → List Ev → Prop) :
    (α : Type) → FreerMonad (EffectOp I) α → List Ev → Prop
  | _, .ret _, _ => True
  | _, .vis (.call o) k, h =>
      I.pre h o ∧ ∀ r, I.post h o r → stepInv (h ++ [I.log o r]) ∧ R _ (k r) (h ++ [I.log o r])
  | _, .vis .snapshot k, h => R _ (k (Ghost.mk h)) h
  | _, .iter init body k, h => R _ (unfoldIter init body k) h

/-- Coinductive per-step safety: every reachable syscall obeys `I.pre` and preserves `stepInv`,
however long the program runs (including infinite server loops). -/
def Always (stepInv : List Ev → Prop) (α : Type) (x : FreerMonad (EffectOp I) α) (h : List Ev) : Prop :=
  AlwaysF stepInv (Always stepInv) α x h
coinductive_fixpoint monotonicity fun f f' himp => by
  intro α x h; cases x with
  | ret _ => exact id
  | vis c k =>
    cases c with
    | call o => exact fun ⟨hp, hc⟩ => ⟨hp, fun r hr => let ⟨hi, hrec⟩ := hc r hr; ⟨hi, himp _ _ _ hrec⟩⟩
    | snapshot => exact himp _ _ _
  | iter _ _ _ => exact himp _ _ _

/-- Extract `Always inv` directly from any `Triple` proved in `Maintaining inv I`! -/
theorem Always.of_triple {inv : List Ev → Prop} {α : Type} {x : Maintaining inv I α}
    {pre : List Ev → Prop} {post : α → List Ev → Prop} {epost : Unit → Prop}
    (hx : Triple x pre post epost) (h : List Ev) (hpre : pre h) :
    Always inv α x h := by
  refine Always.coinduct inv
    (fun α x h => ∃ (post : α → List Ev → Prop) (epost : Unit → Prop),
      FreerMonad.wp (m := TraceModel Ev) (e := MaintainingOp inv I) x post epost h)
    ?_ α x h ⟨post, epost, hx.le_wp h hpre⟩
  intro α x h ⟨post, epost, hwp⟩
  cases x with
  | ret _ => trivial
  | vis c k =>
    cases c with
    | call o =>
      refine ⟨propOfProp (propMeetLeft hwp), fun r hr => ?_⟩
      have hstep := propHimpApply (propInfApply (propMeetRight hwp) r) hr
      exact ⟨propOfProp (propMeetLeft hstep), ⟨post, epost, propMeetRight hstep⟩⟩
    | snapshot =>
      exact ⟨post, epost, hwp⟩
  | iter init body k =>
    exact ⟨post, epost, (wp_iter_le_unfold (inv := inv) init body k post epost : _ ⊑ _) h hwp⟩

/-- Operational execution steps of `EffectfulProg` / `Maintaining` under any legal OS replies (`I.post`). -/
inductive Reaches {α : Type} : FreerMonad (EffectOp I) α → List Ev → FreerMonad (EffectOp I) α → List Ev → Prop where
  | here (x : FreerMonad (EffectOp I) α) (h : List Ev) : Reaches x h x h
  | call {β : Type} (o : Op β) (k : β → FreerMonad (EffectOp I) α) (h : List Ev) (r : β)
      {y : FreerMonad (EffectOp I) α} {h' : List Ev} :
      I.post h o r → Reaches (k r) (h ++ [I.log o r]) y h' → Reaches (.vis (.call o) k) h y h'
  | snapshot (k : Ghost (List Ev) → FreerMonad (EffectOp I) α) (h : List Ev)
      {y : FreerMonad (EffectOp I) α} {h' : List Ev} :
      Reaches (k (Ghost.mk h)) h y h' → Reaches (.vis .snapshot k) h y h'
  | iter {β : Type} (init : β) (body : β → FreerMonad (EffectOp I) (ForInStep β)) (k : β → FreerMonad (EffectOp I) α)
      (h : List Ev) {y : FreerMonad (EffectOp I) α} {h' : List Ev} :
      Reaches (unfoldIter init body k) h y h' → Reaches (.iter init body k) h y h'

theorem Reaches.trans {α : Type} {x y z : FreerMonad (EffectOp I) α} {h₁ h₂ h₃ : List Ev}
    (h12 : Reaches x h₁ y h₂) (h23 : Reaches y h₂ z h₃) : Reaches x h₁ z h₃ := by
  induction h12 with
  | here => exact h23
  | call o k h r hp _ ih => exact .call o k h r hp (ih h23)
  | snapshot k h _ ih => exact .snapshot k h (ih h23)
  | iter init body k h _ ih => exact .iter init body k h (ih h23)

/-- At every reachable point of any finite or infinite run, the program remains safe. -/
theorem Always.reaches {stepInv : List Ev → Prop} {α : Type} {x y : FreerMonad (EffectOp I) α} {h h' : List Ev}
    (hs : Always stepInv α x h) (hr : Reaches x h y h') : Always stepInv α y h' := by
  induction hr with
  | here => exact hs
  | call o k h r hpost _ ih =>
    rw [Always.eq_1] at hs
    exact ih (hs.2 r hpost).2
  | snapshot k h _ ih => rw [Always.eq_1] at hs; exact ih hs
  | iter init body k h _ ih => rw [Always.eq_1] at hs; exact ih hs

/-- Every syscall the program ever attempts satisfies the OS precondition `I.pre`. -/
theorem Always.pre_of_reaches {stepInv : List Ev → Prop} {α β : Type} {x : FreerMonad (EffectOp I) α} {o : Op β}
    {k : β → FreerMonad (EffectOp I) α} {h h' : List Ev}
    (hs : Always stepInv α x h) (hr : Reaches x h (.vis (.call o) k) h') : I.pre h' o := by
  have hs' := hs.reaches hr
  rw [Always.eq_1] at hs'
  exact hs'.1

/-- At every point in any finite or infinite run, the trace prefix `h'` satisfies `stepInv h'`. -/
theorem Always.inv_of_reaches {stepInv : List Ev → Prop} {α : Type} {x y : FreerMonad (EffectOp I) α} {h h' : List Ev}
    (hs : Always stepInv α x h) (hinv : stepInv h) (hr : Reaches x h y h') : stepInv h' := by
  induction hr with
  | here => exact hinv
  | call o k h r hpost _ ih =>
    rw [Always.eq_1] at hs
    have ⟨hstep, hrec⟩ := hs.2 r hpost
    exact ih hrec hstep
  | snapshot k h _ ih => rw [Always.eq_1] at hs; exact ih hs hinv
  | iter init body k h _ ih => rw [Always.eq_1] at hs; exact ih hs hinv

end Safety

/-! ## 4. Executing `EffectfulProg` / `Maintaining` in Any Base Monad `m` (`IO`, `Option`, …) -/

/-- A handler for interface `I` running in any base monad `m` (e.g. `IO` for real execution,
`Option` for pure mock tests). Its invariant `Inv` guarantees `pre → post`. -/
structure Handler (m : Type → Type) {EPred : Type} [Assertion EPred] [Monad m]
    [WPMonad m Prop EPred] {Op : Type → Type} {Ev : Type} (I : EffectSpec Op Ev) where
  State    : Type
  init     : State
  Inv      : State → List Ev → Prop := fun _ _ => True
  inv_init : Inv init [] := by trivial
  exec     : ∀ {α : Type}, State → (o : Op α) → m (α × State)
  epost    : EPred
  exec_ok  : ∀ {α : Type} s h (o : Op α), Inv s h → I.pre h o →
    wp (exec s o) (fun r => I.post h o r.1 ∧ Inv r.2 (h ++ [I.log o r.1])) epost

/-- Convenience alias for a real Lean `IO` handler. -/
abbrev IOHandler {Op : Type → Type} {Ev : Type} (I : EffectSpec Op Ev) := Handler IO I

section Run
variable {m : Type → Type} {EPred : Type} [Assertion EPred] [Monad m] [WPMonad m Prop EPred]
  {Op : Type → Type} {Ev : Type} {I : EffectSpec Op Ev}

def handle (hdl : Handler m I) {α : Type} :
    EffectOp I α → StateT (Ghost (List Ev) × hdl.State) m α
  | .call o => fun (gh, s) => do
      let (r, s') ← hdl.exec s o
      pure (r, (gh.modify (· ++ [I.log o r]), s'))
  | .snapshot => fun (gh, s) => pure (gh, (gh, s))

/-- Execute any `EffectfulProg I` or `Maintaining inv I` against any `Handler m I` (`IO`, `Option`, …).
The trace is `Ghost` (erased at runtime). -/
def run [∀ α, CCPO (m α)] [MonoBind m] (hdl : Handler m I) {α : Type} :
    FreerMonad (EffectOp I) α → StateT (Ghost (List Ev) × hdl.State) m α
  | .ret x => pure x
  | .vis c k => handle hdl c >>= fun r => run hdl (k r)
  | .iter init body k => Loop.forIn.loop (fun _ b => run hdl (body b)) init >>= fun b => run hdl (k b)

/-- Execute a program keeping the **concrete** `List Ev` trace (great for pure `#eval` tests). -/
def runTrace [∀ α, CCPO (m α)] [MonoBind m] (hdl : Handler m I) {α : Type} :
    FreerMonad (EffectOp I) α → StateT (List Ev × hdl.State) m α
  | .ret x => pure x
  | .vis (.call o) k => (fun (h, s) => do
      let (r, s') ← hdl.exec s o
      pure (r, (h ++ [I.log o r], s'))) >>= fun r => runTrace hdl (k r)
  | .vis .snapshot k => (fun (h, s) => pure (Ghost.mk h, (h, s))) >>= fun gh => runTrace hdl (k gh)
  | .iter init body k => Loop.forIn.loop (fun _ b => runTrace hdl (body b)) init >>= fun b => runTrace hdl (k b)

/-- Execute a program from the empty trace and handler's initial state, discarding ghost state. -/
def execM [∀ α, CCPO (m α)] [MonoBind m] (hdl : Handler m I) {α : Type} (x : FreerMonad (EffectOp I) α) : m α :=
  Prod.fst <$> (run hdl x).run (Ghost.mk [], hdl.init)

/-- Execute a program in real Lean `IO` from the empty trace and handler's initial state. -/
def execIO (hdl : IOHandler I) {α : Type} (x : FreerMonad (EffectOp I) α) : IO α :=
  execM hdl x

private def holds (hdl : Handler m I) (P : List Ev → Prop) : Ghost (List Ev) × hdl.State → Prop :=
  fun (gh, s) => P gh.reveal ∧ hdl.Inv s gh.reveal

private def down (hdl : Handler m I) (G : Ghost (List Ev) × hdl.State → Prop) : List Ev → Prop :=
  fun h => ∀ s, hdl.Inv s h → G (Ghost.mk h, s)

private theorem holds_le_of_le_down (hdl : Handler m I) {P : List Ev → Prop}
    {G : Ghost (List Ev) × hdl.State → Prop} (h : P ⊑ down hdl G) : holds hdl P ⊑ G := by
  intro ⟨gh, s⟩ ⟨hp, hinv⟩
  have := h gh.reveal hp s hinv
  rwa [Ghost.mk_reveal] at this

private theorem le_down_of_holds_le (hdl : Handler m I) {P : List Ev → Prop}
    {G : Ghost (List Ev) × hdl.State → Prop} (h : holds hdl P ⊑ G) : P ⊑ down hdl G :=
  fun t hp s hinv => h (Ghost.mk t, s) ⟨by simpa using hp, by simpa using hinv⟩

private theorem holds_mono (hdl : Handler m I) {P P' : List Ev → Prop} (h : P ⊑ P') :
    holds hdl P ⊑ holds hdl P' :=
  fun _ ⟨hp, hi⟩ => ⟨h _ hp, hi⟩

/-- Generic adequacy for **any** base monad `m` (`IO`, `Option`, `ExceptT`, …):
a proved Velvet WP (for `EffectfulProg I` or `Maintaining inv I`) holds of `run hdl x`. -/
theorem adequate {div_post : EPred} {div_pre : EPred → Prop}
    [∀ α, CCPO (m α)] [MonoBind m] [WPPartial m Prop EPred div_post div_pre]
    (hdl : Handler m I) {inv : List Ev → Prop} {D : Unit → Prop} {F : EPred}
    (he : hdl.epost ⊑ F) (hdiv : D () → div_pre F) {α : Type} (x : Maintaining inv I α) :
    ∀ (post : α → List Ev → Prop),
      holds hdl (FreerMonad.wp (m := TraceModel Ev) x post D) ⊑
        wp (run hdl x) (fun a => holds hdl (post a)) F := by
  induction x with
  | ret val =>
    intro post; simp only [FreerMonad.wp, run]
    exact WPMonad.pure_le_wp_pure (m := StateT (Ghost (List Ev) × hdl.State) m) val
      (fun a => holds hdl (post a)) F
  | vis c k ih =>
    intro post; simp only [FreerMonad.wp, run]
    refine PartialOrder.rel_trans ?_
      (WPMonad.bind_le_wp_bind (m := StateT (Ghost (List Ev) × hdl.State) m) (handle hdl c) _ _ _)
    cases (c : EffectOp I _) with
    | call o =>
      intro ⟨gh, s⟩ ⟨hwp, hinv⟩
      rw [StateT.wp_apply_eq]
      show wp (hdl.exec s o >>= fun r => pure (r.1, (gh.modify (· ++ [I.log o r.1]), r.2))) _ _
      refine WPMonad.bind_le_wp_bind (m := m) (hdl.exec s o) _ _ _ ?_
      have hok := hdl.exec_ok s gh.reveal o hinv (propOfProp (propMeetLeft hwp))
      refine WP.wp_trans_monotone (hdl.exec s o) _ _ hdl.epost F he
        (fun ⟨r, s'⟩ ⟨hpost, hinv'⟩ => ?_) hok
      refine WPMonad.pure_le_wp_pure (m := m) _ _ _ ?_
      have hcont := propMeetRight (propHimpApply (propInfApply (propMeetRight hwp) r) hpost)
      exact ih r post (gh.modify (· ++ [I.log o r]), s') ⟨by simpa using hcont, by simpa using hinv'⟩
    | snapshot =>
      intro ⟨gh, s⟩ ⟨hwp, hinv⟩
      rw [StateT.wp_apply_eq]
      refine WPMonad.pure_le_wp_pure (m := m) _ _ _ ?_
      have hwp' : FreerMonad.wp (m := TraceModel Ev) (e := MaintainingOp inv I) (k (Ghost.mk gh.reveal)) post D gh.reveal := hwp
      rw [Ghost.mk_reveal] at hwp'
      exact ih gh post (gh, s) ⟨hwp', hinv⟩
  | iter init body k body_ih k_ih =>
    intro post; simp only [FreerMonad.wp, run]
    refine holds_le_of_le_down hdl ?_
    apply join_le
    · apply iSup_le; intro loopInv; apply iSup_le; intro stepPost
      apply ofProp_meet_le_right; intro hdiv'; apply ofProp_meet_le_right; intro hdone
      apply ofProp_meet_le_right; intro hyield; apply ofProp_meet_le_left; intro hbody
      refine le_down_of_holds_le hdl ?_
      have hloop : Triple
          (Loop.forIn.loop (fun _ b => run hdl (body b)) init)
          (holds hdl (loopInv init))
          (fun b => holds hdl (FreerMonad.wp (m := TraceModel Ev) (k b) post D))
          F :=
        Loop.forInLoop_partial (fun _ b => run hdl (body b)) init
          (fun | .inl b => holds hdl (loopInv b)
               | .inr b => holds hdl (FreerMonad.wp (m := TraceModel Ev) (k b) post D))
          F
          (fun b st hb => hdiv (hdiv' b st.1.reveal hb.1))
          (fun b => Triple.intro (PartialOrder.rel_trans (holds_mono hdl (hbody b))
            (PartialOrder.rel_trans (body_ih b _)
              (WP.wp_consequence _ _ _ _ fun r => by
                cases r with
                | yield b' => exact holds_mono hdl (hyield b b')
                | done b' => exact holds_mono hdl (hdone b b')))))
      exact PartialOrder.rel_trans hloop.le_wp (PartialOrder.rel_trans
        (WP.wp_consequence _ _ _ F fun b => k_ih b post)
        (WPMonad.bind_le_wp_bind _ _ _ F))
    · apply iSup_le; intro loopInv; apply iSup_le; intro measure
      apply ofProp_meet_le_right; intro hdone; apply ofProp_meet_le_left; intro hbody
      refine le_down_of_holds_le hdl ?_
      have hloop : Triple
          (Loop.forIn.loop (fun _ b => run hdl (body b)) init)
          (holds hdl (loopInv (.yield init)))
          (fun b => holds hdl (loopInv (.done b)))
          F := by
        refine Loop.forInLoop_total _ init (fun r => holds hdl (loopInv r)) measure
          F fun b => Triple.intro ?_
        refine PartialOrder.rel_trans (holds_mono hdl (hbody b))
          (PartialOrder.rel_trans (body_ih b _) (WP.wp_consequence _ _ _ _ fun r => ?_))
        cases r with
        | done b' => exact PartialOrder.rel_refl
        | yield b' =>
          refine le_meet _ _ _ (holds_mono hdl (meet_le_left _ _)) (holds_le_of_le_down hdl ?_)
          apply ofProp_meet_le_right; intro hm
          exact le_down_of_holds_le hdl (PartialOrder.rel_trans (le_top _) (top_le_ofProp _ hm))
      exact PartialOrder.rel_trans hloop.le_wp (PartialOrder.rel_trans
        (WP.wp_consequence _ _ _ F fun b =>
          PartialOrder.rel_trans (holds_mono hdl (hdone b)) (k_ih b post))
        (WPMonad.bind_le_wp_bind _ _ _ F))

/-- Generic soundness for **any** base monad `m` (`IO`, `Option`, `ExceptT`, …):
running a proved `Triple` from the empty trace `[]` and `hdl.init` satisfies `wp` in `m`. -/
theorem run_sound {div_post : EPred} {div_pre : EPred → Prop}
    [∀ α, CCPO (m α)] [MonoBind m] [WPPartial m Prop EPred div_post div_pre]
    (hdl : Handler m I) {inv : List Ev → Prop} {α : Type} {x : Maintaining inv I α}
    {pre : List Ev → Prop} {post : α → List Ev → Prop} {epost : Unit → Prop} {F : EPred}
    (he : hdl.epost ⊑ F) (hdiv : epost () → div_pre F)
    (hx : Triple x pre post epost) (hpre : pre []) :
    wp ((run hdl x).run (Ghost.mk [], hdl.init))
      (fun p => post p.1 p.2.1.reveal ∧ hdl.Inv p.2.2 p.2.1.reveal) F := by
  have h := adequate hdl he hdiv x post (Ghost.mk [], hdl.init)
    ⟨by rw [Ghost.reveal_mk]; exact hx.le_wp [] hpre, by rw [Ghost.reveal_mk]; exact hdl.inv_init⟩
  rwa [StateT.wp_apply_eq] at h

/-- Soundness for real `IO` execution: if a proved program terminates in Lean's `IO`,
its result and ghost trace satisfy `post`; an `IO` error can only be a handler stop or divergence. -/
theorem runIO_sound (hdl : IOHandler I) {inv : List Ev → Prop} {α : Type} {x : Maintaining inv I α}
    {pre : List Ev → Prop} {post : α → List Ev → Prop} {epost : Unit → Prop}
    (hx : Triple x pre post epost) (hpre : pre []) (w : Void IO.RealWorld) :
    match (run hdl x).run (Ghost.mk [], hdl.init) w with
    | .ok (a, gh, _) _ => post a gh.reveal
    | .error e _ => hdl.epost.1 e ∨ (e = Classical.ofNonempty ∧ (hdl.epost.2 ∨ epost ())) := by
  have h := run_sound hdl (F := (hdl.epost.1, hdl.epost.2 ∨ epost ()))
    (And.intro (fun _ he => he) Or.inl) (fun hd => Or.inr (Or.inr hd)) hx hpre w
  revert h
  generalize (run hdl x).run (Ghost.mk [], hdl.init) w = r
  intro h
  cases r with
  | error e _ => exact h
  | ok p _ => exact h.1

/-- Soundness for a **total** (`signals False`) program on a non-throwing `IO` handler:
in Lean's `IO` model, the run always succeeds (`.ok`) and satisfies `post`. -/
theorem runIO_total (hdl : IOHandler I) {inv : List Ev → Prop} {α : Type} {x : Maintaining inv I α}
    {pre : List Ev → Prop} {post : α → List Ev → Prop} {epost : Unit → Prop}
    (hx : Triple x pre post epost) (hpre : pre []) (w : Void IO.RealWorld)
    (hd : ¬ epost () := by simp [Named.mk_eq])
    (h1 : ∀ e, ¬ hdl.epost.1 e := by first | exact fun _ h => h | exact fun _ h => h.elim id id)
    (h2 : ¬ hdl.epost.2 := by first | exact fun h => h | exact fun h => h.elim id id) :
    ∃ a gh s w', (run hdl x).run (Ghost.mk [], hdl.init) w = .ok (a, gh, s) w' ∧ post a gh.reveal := by
  have h := runIO_sound hdl hx hpre w
  revert h
  generalize (run hdl x).run (Ghost.mk [], hdl.init) w = r
  cases r with
  | ok p w' => exact fun h => ⟨p.1, p.2.1, p.2.2, w', rfl, h⟩
  | error e _ => exact fun h => (h.elim (h1 e) fun h => h.2.elim h2 hd).elim

end Run

/-! ## 5. Composing Two Effect Specs (`EffectSpec.sum` & `Handler.sum`) -/

/-- Combined operations of two effect specs. -/
inductive SumOp (Op₁ Op₂ : Type → Type) : Type → Type where
  | inl {α : Type} (o : Op₁ α) : SumOp Op₁ Op₂ α
  | inr {α : Type} (o : Op₂ α) : SumOp Op₁ Op₂ α

def lefts {Ev₁ Ev₂ : Type} (h : List (Ev₁ ⊕ Ev₂)) : List Ev₁ :=
  h.filterMap fun | .inl e => some e | .inr _ => none

def rights {Ev₁ Ev₂ : Type} (h : List (Ev₁ ⊕ Ev₂)) : List Ev₂ :=
  h.filterMap fun | .inl _ => none | .inr e => some e

@[simp, grind =] theorem lefts_nil {Ev₁ Ev₂ : Type} : lefts ([] : List (Ev₁ ⊕ Ev₂)) = [] := rfl
@[simp, grind =] theorem rights_nil {Ev₁ Ev₂ : Type} : rights ([] : List (Ev₁ ⊕ Ev₂)) = [] := rfl
@[simp] theorem lefts_append {Ev₁ Ev₂ : Type} (h₁ h₂ : List (Ev₁ ⊕ Ev₂)) :
    lefts (h₁ ++ h₂) = lefts h₁ ++ lefts h₂ := by simp [lefts]
@[simp] theorem rights_append {Ev₁ Ev₂ : Type} (h₁ h₂ : List (Ev₁ ⊕ Ev₂)) :
    rights (h₁ ++ h₂) = rights h₁ ++ rights h₂ := by simp [rights]
@[simp] theorem lefts_cons_inl {Ev₁ Ev₂ : Type} (e : Ev₁) (h : List (Ev₁ ⊕ Ev₂)) :
    lefts (.inl e :: h) = e :: lefts h := rfl
@[simp] theorem lefts_cons_inr {Ev₁ Ev₂ : Type} (e : Ev₂) (h : List (Ev₁ ⊕ Ev₂)) :
    lefts (.inr e :: h) = lefts h := rfl
@[simp] theorem rights_cons_inl {Ev₁ Ev₂ : Type} (e : Ev₁) (h : List (Ev₁ ⊕ Ev₂)) :
    rights (.inl e :: h) = rights h := rfl
@[simp] theorem rights_cons_inr {Ev₁ Ev₂ : Type} (e : Ev₂) (h : List (Ev₁ ⊕ Ev₂)) :
    rights (.inr e :: h) = e :: rights h := rfl
@[simp, grind =] theorem lefts_append_inl {Ev₁ Ev₂ : Type} (h : List (Ev₁ ⊕ Ev₂)) (e : Ev₁) :
    lefts (h ++ [.inl e]) = lefts h ++ [e] := by simp
@[simp, grind =] theorem lefts_append_inr {Ev₁ Ev₂ : Type} (h : List (Ev₁ ⊕ Ev₂)) (e : Ev₂) :
    lefts (h ++ [.inr e]) = lefts h := by simp
@[simp, grind =] theorem rights_append_inl {Ev₁ Ev₂ : Type} (h : List (Ev₁ ⊕ Ev₂)) (e : Ev₁) :
    rights (h ++ [.inl e]) = rights h := by simp
@[simp, grind =] theorem rights_append_inr {Ev₁ Ev₂ : Type} (h : List (Ev₁ ⊕ Ev₂)) (e : Ev₂) :
    rights (h ++ [.inr e]) = rights h ++ [e] := by simp

/-- Combine two `EffectSpec`s into one; each side's `pre`/`post` sees only its own events. -/
def EffectSpec.sum {Op₁ Op₂ : Type → Type} {Ev₁ Ev₂ : Type}
    (I₁ : EffectSpec Op₁ Ev₁) (I₂ : EffectSpec Op₂ Ev₂) :
    EffectSpec (SumOp Op₁ Op₂) (Ev₁ ⊕ Ev₂) where
  log
    | .inl o, r => .inl (I₁.log o r)
    | .inr o, r => .inr (I₂.log o r)
  pre h
    | .inl o => I₁.pre (lefts h) o
    | .inr o => I₂.pre (rights h) o
  post h
    | .inl o, r => I₁.post (lefts h) o r
    | .inr o, r => I₂.post (rights h) o r

section SumLemmas
variable {Op₁ Op₂ : Type → Type} {Ev₁ Ev₂ : Type} (I₁ : EffectSpec Op₁ Ev₁) (I₂ : EffectSpec Op₂ Ev₂)

@[simp, grind =] theorem sum_log_inl {α : Type} (o : Op₁ α) (r : α) :
    (I₁.sum I₂).log (.inl o) r = .inl (I₁.log o r) := rfl
@[simp, grind =] theorem sum_log_inr {α : Type} (o : Op₂ α) (r : α) :
    (I₁.sum I₂).log (.inr o) r = .inr (I₂.log o r) := rfl
@[simp, grind =] theorem sum_pre_inl {α : Type} (h : List (Ev₁ ⊕ Ev₂)) (o : Op₁ α) :
    (I₁.sum I₂).pre h (.inl o) = I₁.pre (lefts h) o := rfl
@[simp, grind =] theorem sum_pre_inr {α : Type} (h : List (Ev₁ ⊕ Ev₂)) (o : Op₂ α) :
    (I₁.sum I₂).pre h (.inr o) = I₂.pre (rights h) o := rfl
@[simp, grind =] theorem sum_post_inl {α : Type} (h : List (Ev₁ ⊕ Ev₂)) (o : Op₁ α) (r : α) :
    (I₁.sum I₂).post h (.inl o) r = I₁.post (lefts h) o r := rfl
@[simp, grind =] theorem sum_post_inr {α : Type} (h : List (Ev₁ ⊕ Ev₂)) (o : Op₂ α) (r : α) :
    (I₁.sum I₂).post h (.inr o) r = I₂.post (rights h) o r := rfl

end SumLemmas

/-- Combine any two handlers in the same base monad `m`. -/
def Handler.sum {m : Type → Type} {EPred : Type} [Assertion EPred] [Monad m] [WPMonad m Prop EPred]
    {Op₁ Op₂ : Type → Type} {Ev₁ Ev₂ : Type} {I₁ : EffectSpec Op₁ Ev₁} {I₂ : EffectSpec Op₂ Ev₂}
    (h₁ : Handler m I₁) (h₂ : Handler m I₂)
    (epost : EPred) (he₁ : h₁.epost ⊑ epost) (he₂ : h₂.epost ⊑ epost) :
    Handler m (I₁.sum I₂) where
  State := h₁.State × h₂.State
  init := (h₁.init, h₂.init)
  Inv s h := h₁.Inv s.1 (lefts h) ∧ h₂.Inv s.2 (rights h)
  inv_init := ⟨h₁.inv_init, h₂.inv_init⟩
  exec s
    | .inl o => h₁.exec s.1 o >>= fun p => pure (p.1, (p.2, s.2))
    | .inr o => h₂.exec s.2 o >>= fun p => pure (p.1, (s.1, p.2))
  epost := epost
  exec_ok s h o hinv hpre := by
    obtain ⟨hi₁, hi₂⟩ := hinv
    cases o with
    | inl o =>
      refine WPMonad.bind_le_wp_bind (m := m) (h₁.exec s.1 o) _ _ _ ?_
      refine WP.wp_trans_monotone (h₁.exec s.1 o) _ _ h₁.epost epost he₁ (fun ⟨r, s₁'⟩ ⟨hp, hi₁'⟩ => ?_)
        (h₁.exec_ok s.1 (lefts h) o hi₁ hpre)
      refine WPMonad.pure_le_wp_pure (m := m) _ _ _ ?_
      exact ⟨hp, by simpa using hi₁', by simpa using hi₂⟩
    | inr o =>
      refine WPMonad.bind_le_wp_bind (m := m) (h₂.exec s.2 o) _ _ _ ?_
      refine WP.wp_trans_monotone (h₂.exec s.2 o) _ _ h₂.epost epost he₂ (fun ⟨r, s₂'⟩ ⟨hp, hi₂'⟩ => ?_)
        (h₂.exec_ok s.2 (rights h) o hi₂ hpre)
      refine WPMonad.pure_le_wp_pure (m := m) _ _ _ ?_
      exact ⟨hp, by simpa using hi₁, by simpa using hi₂'⟩

/-- Convenience combinator for two `IO` handlers. -/
def Handler.sumIO {Op₁ Op₂ : Type → Type} {Ev₁ Ev₂ : Type}
    {I₁ : EffectSpec Op₁ Ev₁} {I₂ : EffectSpec Op₂ Ev₂}
    (h₁ : IOHandler I₁) (h₂ : IOHandler I₂) : IOHandler (I₁.sum I₂) :=
  Handler.sum h₁ h₂ (fun e => h₁.epost.1 e ∨ h₂.epost.1 e, h₁.epost.2 ∨ h₂.epost.2)
    (And.intro (fun _ => Or.inl) Or.inl) (And.intro (fun _ => Or.inr) Or.inr)

end Effectful
