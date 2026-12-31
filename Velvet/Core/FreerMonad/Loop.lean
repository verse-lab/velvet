module

public import Velvet.Core.FreerMonad.WP
public import Velvet.Core.Loop.Specs

/-!
# Loop specifications for `FreerMonad`

The `while` specs of `Velvet.Core.Loop.Specs`, for a `FreerMonad e` interpreted into `m`. Loops
route to `iter`, so each spec is a wrapper around one of two core lemmas about `iter`.
-/

@[expose] public section

open Std.WP Lean.Order Loop Loop.Gadget

universe u v z uμ

namespace FreerMonad

variable {m : Type u → Type v} {Pred EPred : Type u} {divergencePre : EPred → Pred}
  [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
  [∀ γ, CCPO (m γ)] [WPAdmissible m divergencePre]
  {e : Type u → Type z} [∀ α, WP (e α) α Pred EPred]

/-- Partial-correctness rule for `iter`: every iteration re-establishes `inv`, and every exit
establishes `exit`. -/
theorem whileLoopPartial_core
    {β : Type u} {init : β} {f : Unit → β → FreerMonad e (ForInStep β)} {einv : EPred}
    (inv exit : β → Pred)
    (hdiv : ∀ b, inv b ⊑ divergencePre einv)
    (step : ∀ b, Triple m (f () b) (binderNameHint b inv <| inv b) (ForInStep.elim exit inv) einv) :
    Triple m (forIn PartialLoop.mk init f) (inv init) exit einv := by
  letI := wpMonadInst (m := m) (e := e) (divergencePre := divergencePre)
  refine ⟨?_⟩
  change inv init ⊑ Std.WP.wp (self := wpInst (m := m)) (FreerMonad.iter init (f ()) .ret) exit einv
  rw [wp_eq]
  simp only [FreerMonad.wp]
  apply le_join_of_le_left
  apply le_iSup_of_le inv
  apply le_iSup_of_le (fun _ => ForInStep.elim exit inv)
  refine le_meet _ _ _ (le_meet _ _ _ (le_meet _ _ _ (le_meet _ _ _ ?_ PartialOrder.rel_refl) ?_) ?_) ?_
  · exact CompleteLattice.le_ofProp _ _ fun b => by rw [← wp_eq]; exact (step b).le_wp
  · exact CompleteLattice.le_ofProp _ _ fun _ _ => PartialOrder.rel_refl
  · exact CompleteLattice.le_ofProp _ _ fun _ _ => PartialOrder.rel_refl
  · exact CompleteLattice.le_ofProp _ _ hdiv

/-- Total-correctness rule for `iter`: every iteration re-establishes `inv` and decreases
`measure`, and every exit establishes `exit`. -/
theorem whileLoopTotal_core
    {β : Type u} {init : β} {f : Unit → β → FreerMonad e (ForInStep β)} {einv : EPred}
    (inv exit : β → Pred) {μ : Type uμ} [WellFoundedRelation μ] (measure : β → Named.Measure μ)
    (step : ∀ b,
      Triple m (f () b) (binderNameHint b inv <| inv b) (decreasingPost inv measure exit b) einv) :
    Triple m (forIn Lean.Loop.mk init f) (inv init) exit einv := by
  letI := wpMonadInst (m := m) (e := e) (divergencePre := divergencePre)
  refine ⟨?_⟩
  change inv init ⊑ Std.WP.wp (self := wpInst (m := m)) (FreerMonad.iter init (f ()) .ret) exit einv
  rw [wp_eq]
  simp only [FreerMonad.wp]
  apply le_join_of_le_right
  apply le_iSup_of_le (fun | .yield b => inv b | .done b => exit b)
  apply le_iSup_of_le ⟨InvImage WellFoundedRelation.rel (fun b => (measure b).value),
    InvImage.wf _ WellFoundedRelation.wf⟩
  refine le_meet _ _ _ (le_meet _ _ _ ?_ PartialOrder.rel_refl)
    (CompleteLattice.le_ofProp _ _ fun _ => PartialOrder.rel_refl)
  refine CompleteLattice.le_ofProp _ _ fun b => PartialOrder.rel_trans (step b).le_wp ?_
  rw [← wp_eq]
  apply WP.wp_monotone_post
  intro r
  cases r with
  | done b' => exact PartialOrder.rel_refl
  | yield b' =>
    show decreasingPost inv measure exit b (.yield b') ⊑ _
    cases hb : measure b with
    | mk name stx current =>
      cases hb' : measure b' with
      | mk name' stx' next =>
        simp only [decreasingPost, ForInStep.elim, InvImage, hb, hb', Named.mk_eq]
        exact le_meet _ _ _ (meet_le_right _ _) (meet_le_left _ _)

/-- A partial-correctness `while` loop without `done_with`. -/
theorem Spec.whileLoopPartial
    {β : Type u} {init : β} {f : Unit → β → FreerMonad e (ForInStep β)} {einv : EPred}
    {Q : β → Pred} (inv : β → Pred)
    (hdiv : ∀ b, inv b ⊑ divergencePre einv)
    (step : ∀ b, Triple m (f () b) (binderNameHint b inv <| inv b) (ForInStep.elim Q inv) einv) :
    Triple m (Gadget.whileLoopPartial init f inv none) (inv init) Q einv :=
  whileLoopPartial_core inv Q hdiv step

/-- A partial-correctness `while` loop with `done_with`. -/
theorem Spec.whileLoopPartialAndDone
    {β : Type u} {init : β} {f : Unit → β → FreerMonad e (ForInStep β)} {einv : EPred}
    (inv done : β → Pred)
    (hdiv : ∀ b, inv b ⊑ divergencePre einv)
    (step : ∀ b, Triple m (f () b) (binderNameHint b inv <| inv b) (ForInStep.elim done inv) einv) :
    Triple m (Gadget.whileLoopPartial init f inv (some done)) (inv init)
      (fun b => binderNameHint b done <| done b) einv :=
  whileLoopPartial_core inv done hdiv step

/-- A partial-correctness `while` loop with `done_with` whose body can `return`. -/
theorem Spec.whileLoopPartialAndDoneReturning
    {γ τ : Type u} {init : Option γ × τ}
    {f : Unit → Option γ × τ → FreerMonad e (ForInStep (Option γ × τ))} {einv : EPred}
    {Q : Option γ × τ → Pred} (inv done : τ → Pred)
    (hdiv : ∀ s, inv s ⊑ divergencePre einv)
    (step : ∀ s, Triple m (f () (none, s)) (binderNameHint s inv <| inv s)
      (ForInStep.elim (onExit Q done) (noReturn inv)) einv)
    (hD : ∀ s, binderNameHint s done (done s) ⊑ Q (none, s)) :
    Triple m (Gadget.whileLoopPartialReturning init f inv (some done)) (noReturn inv init) Q einv :=
  letI := wpMonadInst (m := m) (e := e) (divergencePre := divergencePre)
  triple_onExit (whileLoopPartial_core (noReturn inv) _ (noReturn_le hdiv)
    (noReturn_step (inv := inv) (x := f ()) (post := fun _ => ForInStep.elim (onExit Q done) (noReturn inv))
      step)) hD

/-- A partial-correctness `while` loop without `done_with` whose body can `return`. -/
theorem Spec.whileLoopPartialReturning
    {γ τ : Type u} {init : Option γ × τ}
    {f : Unit → Option γ × τ → FreerMonad e (ForInStep (Option γ × τ))} {einv : EPred}
    {Q : Option γ × τ → Pred} (inv : τ → Pred)
    (hdiv : ∀ s, inv s ⊑ divergencePre einv)
    (step : ∀ s, Triple m (f () (none, s)) (binderNameHint s inv <| inv s)
      (ForInStep.elim Q (noReturn inv)) einv) :
    Triple m (Gadget.whileLoopPartialReturning init f inv none) (noReturn inv init) Q einv :=
  letI := wpMonadInst (m := m) (e := e) (divergencePre := divergencePre)
  whileLoopPartial_core (noReturn inv) Q (noReturn_le hdiv)
    (noReturn_step (inv := inv) (x := f ()) (post := fun _ => ForInStep.elim Q (noReturn inv)) step)

/-- A total-correctness `while` loop without `done_with`. -/
theorem Spec.whileLoopTotal
    {β : Type u} {init : β} {f : Unit → β → FreerMonad e (ForInStep β)} {einv : EPred}
    {Q : β → Pred} (inv : β → Pred)
    {μ : Type uμ} [WellFoundedRelation μ] (measure : β → Named.Measure μ)
    (step : ∀ b,
      Triple m (f () b) (binderNameHint b inv <| inv b) (decreasingPost inv measure Q b) einv) :
    Triple m (Gadget.whileLoopTotal init f inv none (Ghost.mk measure)) (inv init) Q einv :=
  whileLoopTotal_core inv Q measure step

/-- A total-correctness `while` loop with `done_with`. -/
theorem Spec.whileLoopTotalAndDone
    {β : Type u} {init : β} {f : Unit → β → FreerMonad e (ForInStep β)} {einv : EPred}
    (inv done : β → Pred) {μ : Type uμ} [WellFoundedRelation μ] (measure : β → Named.Measure μ)
    (step : ∀ b,
      Triple m (f () b) (binderNameHint b inv <| inv b) (decreasingPost inv measure done b) einv) :
    Triple m (Gadget.whileLoopTotal init f inv (some done) (Ghost.mk measure)) (inv init)
      (fun b => binderNameHint b done <| done b) einv :=
  whileLoopTotal_core inv done measure step

/-- A total-correctness `while` loop with `done_with` whose body can `return`. -/
theorem Spec.whileLoopTotalAndDoneReturning
    {γ τ : Type u} {init : Option γ × τ}
    {f : Unit → Option γ × τ → FreerMonad e (ForInStep (Option γ × τ))} {einv : EPred}
    {Q : Option γ × τ → Pred} (inv done : τ → Pred)
    {μ : Type uμ} [WellFoundedRelation μ] (measure : τ → Named.Measure μ)
    (step : ∀ s,
      Triple m (f () (none, s)) (binderNameHint s inv <| inv s)
        (decreasingPost (noReturn inv) (fun b => measure b.2) (onExit Q done) (none, s)) einv)
    (hD : ∀ s, binderNameHint s done (done s) ⊑ Q (none, s)) :
    Triple m (Gadget.whileLoopTotalReturning init f inv (some done) (Ghost.mk measure)) (noReturn inv init) Q einv :=
  letI := wpMonadInst (m := m) (e := e) (divergencePre := divergencePre)
  triple_onExit (whileLoopTotal_core (noReturn inv) _ (fun b => measure b.2)
    (noReturn_step (inv := inv) (x := f ())
      (post := fun b => decreasingPost (noReturn inv) (fun b => measure b.2) (onExit Q done) b)
      step)) hD

/-- A total-correctness `while` loop without `done_with` whose body can `return`. -/
theorem Spec.whileLoopTotalReturning
    {γ τ : Type u} {init : Option γ × τ}
    {f : Unit → Option γ × τ → FreerMonad e (ForInStep (Option γ × τ))} {einv : EPred}
    {Q : Option γ × τ → Pred} (inv : τ → Pred)
    {μ : Type uμ} [WellFoundedRelation μ] (measure : τ → Named.Measure μ)
    (step : ∀ s,
      Triple m (f () (none, s)) (binderNameHint s inv <| inv s)
        (decreasingPost (noReturn inv) (fun b => measure b.2) Q (none, s)) einv) :
    Triple m (Gadget.whileLoopTotalReturning init f inv none (Ghost.mk measure)) (noReturn inv init) Q einv :=
  letI := wpMonadInst (m := m) (e := e) (divergencePre := divergencePre)
  whileLoopTotal_core (noReturn inv) Q (fun b => measure b.2)
    (noReturn_step (inv := inv) (x := f ())
      (post := fun b => decreasingPost (noReturn inv) (fun b => measure b.2) Q b) step)

end FreerMonad

end
