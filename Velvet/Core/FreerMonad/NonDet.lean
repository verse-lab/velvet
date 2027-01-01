module

public import Velvet.Core.FreerMonad.WP
public import Velvet.Core.NonDet.Soundness

@[expose] public section

open Std.WP Lean.Order Loop.Gadget


universe u v w z

/-! # Non-determinism as a `FreerMonad` effect

`NonDetT` is re-derived here as `FreerMonad (EffSum (BaseEff m) (PickEff mode m))`:

* `BaseEff m` covers `NonDetT.vis`,
* `PickEff mode m` covers `NonDetT.pickCont`,
* `FreerMonad.iter` covers `NonDetT.repeatCont`.

The demonic soundness theorem is then an instance of the generic `FreerMonad.soundness`,
with the single non-trivial obligation discharged by `instLawfulEffWPPickDemonic`. -/

/-- The non-deterministic choice effect: pick a `τ` satisfying `p`.
`m` is a phantom parameter: the *specification* of a failed choice is
`divergencePre`, which is determined by the ambient monad. -/
inductive PickEff (mode : NondetMode) (m : Type u → Type v) : Type u → Type u where
  | pick (τ : Type u) (p : τ → Prop) [wf : Findable p] : PickEff mode m τ

/-- Executable reading of a choice: consult the `Findable` witness generator,
and diverge (`ComputableBot.bot`) when no witness exists. -/
instance instHasInterpreterPick [Monad m] [ComputableBot m] :
    HasInterpreter (PickEff mode m) m where
  interp c := match c with
    | @PickEff.pick _ _ _ _p wf =>
      match wf.find () with
      | none => ComputableBot.bot
      | some x => Pure.pure x

variable {m : Type u → Type v} {Pred : Type w} {EPred : Type z}
variable {divergencePre : EPred → Pred}

/-- Specification reading of a choice: `NondetMode.choice`, i.e. `⨅` over all
witnesses for `demonic` and `⨆` over all witnesses for `angelic`. This is *not*
the WP of the interpretation above -- that is the whole point. -/
noncomputable instance instEffWPPick [Monad m] [Assertion Pred] [∀ (P : Pred), PreservesSup (meet P)]
    [Assertion EPred] [WPMonad m Pred EPred] [∀ γ, CCPO (m γ)]
    [WPAdmissible m divergencePre] :
    WP (PickEff mode m α) α Pred EPred where
  trans c := PredTrans.mk (fun post epost => match c with
    | @PickEff.pick _ _ _ p _ => mode.choice p post (divergencePre epost)) fun hp he => by
    cases c
    exact choice_mono mode _ hp
      (WPDivergence.mono (m := m) he)

@[simp] theorem PickEff.wp_pick [Monad m] [Assertion Pred] [∀ (P : Pred), PreservesSup (meet P)]
    [Assertion EPred] [WPMonad m Pred EPred] [∀ γ, CCPO (m γ)]
    [WPAdmissible m divergencePre] (τ : Type u) (p : τ → Prop) [Findable p] :
    wp (PickEff.pick (mode := mode) (m := m) τ p) =
      fun post epost => mode.choice p post (divergencePre epost) :=
  PredTrans.apply_mk

section Sound
variable [Monad m] [ComputableBot m] [∀ γ, CCPO (m γ)] [LawfulComputableBot m]
variable [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
variable [WPAdmissible m divergencePre]

/-- **The one genuinely non-trivial obligation.** Resolving a demonic choice to the
single `Findable` witness refines the `⨅`-over-all-witnesses specification, and an
empty choice refines the `divergencePre` fallback.

There is deliberately no angelic counterpart: `⨆` over witnesses is *not* refined by
the particular witness `find ()` returns. -/
instance instLawfulEffWPPickDemonic [∀ (P : Pred), PreservesSup (meet P)] :
    LawfulEffWP (PickEff .demonic m) m Pred EPred where
  ewp_le_wp_interp c post epost := by
    match c with
    | @PickEff.pick _ _ _ p wf =>
      rw [PickEff.wp_pick (divergencePre := divergencePre)]
      simp only [le_pi_eq_forall, interp]
      intro post1 epost1
      rw [choice_demonic]
      split
      · rename_i hfind
        have hexists : ¬∃ x, p x := by
          have := Findable.find_none (p := p) (by simpa using hfind)
          simpa using this
        have heq : (⌜¬ ∃ x, p x⌝ : Pred) = ⊤ := by simp [hexists]
        rw [WPAdmissible.wp_computableBot, heq, top_himp]
        exact meet_le_left _ _
      · rename_i x hx
        have hp : p x := Findable.find_some_p hx
        apply PartialOrder.rel_trans (meet_le_right _ _)
        exact PartialOrder.rel_trans
          (iInf_le (i := (⟨x, hp⟩ : {a // p a})) (fun a => post1 a.val))
          (WPMonad.pure_le_wp_pure x post1 epost1)

end Sound

/-- The full non-determinism signature: base effects plus choice. -/
abbrev NonDetEff (mode : NondetMode) (m : Type u → Type v) :=
  EffSum (BaseEff m) (PickEff mode m)

/-- `NonDetT`, re-derived as a `FreerMonad` over `NonDetEff`. -/
abbrev NonDetF (mode : NondetMode) (m : Type u → Type v) :=
  FreerMonad (NonDetEff mode m)

abbrev DemonicF (m : Type u → Type v) := NonDetF .demonic m

noncomputable instance instWPMonadNonDetF [Monad m] [∀ γ, CCPO (m γ)]
    [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    [∀ (P : Pred), PreservesSup (meet P)]
    [WPAdmissible m divergencePre] :
    WPMonad (NonDetF mode m) Pred EPred :=
  FreerMonad.wpMonadInst (m := m) (divergencePre := divergencePre)

instance : MonadLift m (NonDetF mode m) where
  monadLift x := .vis (.inl (.mk x)) .ret

/-- Pick a value of `τ` satisfying `p`. -/
def NonDetF.pickSuchThat (τ : Type u) (p : τ → Prop) [wf : Findable p]
    (_name : Lean.Name := .anonymous) : NonDetF mode m τ :=
  .vis (.inr (PickEff.pick τ p)) .ret

/-- Assume a proposition. -/
def NonDetF.assume' (as : Prop) [Decidable as] : NonDetF mode m PUnit.{u+1} :=
  .vis (.inr (PickEff.pick PUnit.{u+1} (fun _ => as))) .ret

section Specs
variable [Monad m] [ComputableBot m] [∀ γ, CCPO (m γ)] [MonoBind m] [LawfulComputableBot m]
variable [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred] [∀ (P : Pred), PreservesSup (meet P)]
variable [WPAdmissible m divergencePre]

omit [ComputableBot m] [MonoBind m] [LawfulComputableBot m] in
/-- The choice rule is definitionally the same as `NonDetT.wp_pickSuchThat`. -/
@[simp]
theorem NonDetF.wp_pickSuchThat (τ : Type u) (p : τ → Prop) [wf : Findable p]
    (name : Lean.Name) (post : τ → Pred) (epost : EPred) :
    FreerMonad.wp (m := m) (NonDetF.pickSuchThat (mode := mode) (m := m) τ p name) post epost =
      mode.choice p post (divergencePre epost) := by
  simp only [NonDetF.pickSuchThat, FreerMonad.wp, EffSum.wp_inr,
    PickEff.wp_pick (divergencePre := divergencePre)]

/-- **Payoff.** Demonic soundness for the Freer encoding is the generic
`FreerMonad.soundness`; no separate induction over the non-determinism syntax. -/
theorem NonDetF.demonic_soundness {α : Type u} (c : DemonicF m α)
    (post : α → Pred) (epost : EPred) :
    FreerMonad.wp (m := m) c post epost ⊑ wp c.interp post epost :=
  FreerMonad.soundness (divergencePre := divergencePre) c

/-- ... and the triple-level corollary, matching `ExtractNonDet.extract_refines`. -/
theorem NonDetF.demonic_refines {α : Type u} {pre : Pred} {s : DemonicF m α}
    {post : α → Pred} {epost : EPred} :
    Triple s pre post epost → Triple s.interp pre post epost :=
  fun tr => Triple.intro (PartialOrder.rel_trans (FreerMonad.wp_eq (m := m) s post epost ▸ tr.le_wp)
    (NonDetF.demonic_soundness (divergencePre := divergencePre) s post epost))

end Specs

/-! ## Bridge: the existing `NonDetT` syntax embeds, preserving WP on the nose -/

/-- Structural translation of the hand-rolled `NonDetT` syntax into the Freer encoding. -/
def NonDetT.toFreer {mode : NondetMode} {m : Type u → Type v} :
    {α : Type u} → NonDetT mode m α → NonDetF mode m α
  | _, .pure x => .ret x
  | _, .vis x f => .vis (.inl (.mk x)) (fun b => (f b).toFreer)
  | _, @NonDetT.pickCont _ _ _ τ p wf f =>
      .vis (.inr (PickEff.pick (wf := wf) τ p)) (fun t => (f t).toFreer)
  | _, .repeatCont init f cont =>
      .iter init (fun b => (f b).toFreer) (fun b => (cont b).toFreer)

section Bridge
variable [Monad m] [ComputableBot m] [∀ γ, CCPO (m γ)]
variable [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred] [∀ (P : Pred), PreservesSup (meet P)]
variable [WPAdmissible m divergencePre]

omit [ComputableBot m] in
/-- **The two weakest-precondition definitions are literally the same function.** -/
theorem NonDetT.wp_toFreer {α : Type u} (x : NonDetT mode m α)
    (post : α → Pred) (epost : EPred) :
    FreerMonad.wp (m := m) (divergencePre := divergencePre) x.toFreer post epost
      = NonDetT.wp (divergencePre := divergencePre) x post epost := by
  induction x with
  | pure x => rfl
  | vis c f ih =>
      simp only [NonDetT.toFreer, FreerMonad.wp, EffSum.wp_inl, BaseEff.wp_mk, NonDetT.wp, ih]
  | pickCont τ p f ih =>
      simp only [NonDetT.toFreer, FreerMonad.wp, EffSum.wp_inr,
        PickEff.wp_pick (divergencePre := divergencePre), NonDetT.wp, ih]
  | repeatCont init f cont f_ih cont_ih =>
      dsimp only [NonDetT.toFreer, FreerMonad.wp, NonDetT.wp]
      simp only [f_ih, cont_ih]
      rfl

omit [ComputableBot m] in
/-- A triple about `x` is a triple about `x.toFreer`. -/
theorem NonDetT.triple_iff_toFreer {α : Type u} {x : NonDetT mode m α} {pre : Pred}
    {post : α → Pred} {epost : EPred} :
    Triple x pre post epost ↔ FreerMonad.Triple m x.toFreer pre post epost := by
  letI := FreerMonad.wpMonadInst (m := m) (e := NonDetEff mode m)
    (divergencePre := divergencePre)
  constructor <;> intro h <;> refine ⟨?_⟩ <;> have h := h.le_wp
  · rwa [FreerMonad.wp_eq, NonDetT.wp_toFreer, ← NonDetT.wp_eq]
  · rwa [FreerMonad.wp_eq, NonDetT.wp_toFreer, ← NonDetT.wp_eq] at h

end Bridge

end
