module

public import Velvet.Core.FreerMonad.Defs
public import Velvet.Core.FreerMonad.Effects
public import Velvet.Core.Specs
public import Velvet.Core.Partial
public import Std.WP.Gadget.ForIn
public import Velvet.Core.Loop.Specs
public import Std.WP.Triple.SpecLemmas

@[expose] public section

open Lean.Order

open Std.WP Lean.Order Loop.Gadget WPPartial


theorem inf_mono [Assertion Pred] {P P' Q Q' : Pred} (hp : P ⊑ P') (hq : Q ⊑ Q'):
  meet P Q ⊑ meet P' Q' := by
    apply le_meet
    { apply PartialOrder.rel_trans
      apply meet_le_left
      apply hp }
    apply PartialOrder.rel_trans
    apply meet_le_right
    apply hq

variable {m : Type u → Type v} {Pred : Type w} {EPred : Type z}
variable {div_post : EPred} {div_pre : EPred → Pred}
variable [Monad m] [Assertion Pred] [Assertion EPred]

namespace FreerMonad

noncomputable def wp [WPMonad m Pred EPred] [∀ γ, CCPO (m γ)]
    [∀ α, WP (e α) α Pred EPred] [WPPartial m Pred EPred div_post div_pre] {α : Type u}
    (x : FreerMonad e α) (post : α → Pred) (epost : EPred) : Pred :=
  match x with
  | .ret val => post val
  | .vis c f => Std.WP.wp c (fun b => wp (f b) post epost) epost
  | .iter (β := β) init f cont =>
      let partialBranch :=
        ⨆ (inv : β → Pred) (stepPost : β → ForInStep β → Pred),
          ⌜∀ b, inv b ⊑ wp (f b) (stepPost b) epost⌝ ⊓
          inv init ⊓
          ⌜∀ b b', stepPost b (.yield b') ⊑ inv b'⌝ ⊓
          ⌜∀ b b', stepPost b (.done b') ⊑ wp (cont b') post epost⌝ ⊓
          ⌜∀ b, inv b ⊑ div_pre epost⌝
      let totalBranch :=
        ⨆ (inv : ForInStep β → Pred) (rel : {r : β → β → Prop // WellFounded r}),
          ⌜∀ b, inv (.yield b) ⊑ wp (f b)
            (fun r => match r with
              | .yield b' => inv (.yield b') ⊓ ⌜rel.1 b' b⌝
              | .done b' => inv (.done b')) epost⌝ ⊓
          inv (.yield init) ⊓
          ⌜∀ b, inv (.done b) ⊑ wp (cont b) post epost⌝
      partialBranch ⊔ totalBranch

public theorem div_pre_mono [WPMonad m Pred EPred] [∀ γ, CCPO (m γ)]
    [WPPartial m Pred EPred div_post div_pre] {epost epost' : EPred}
    (h : epost ⊑ epost') : div_pre epost ⊑ div_pre epost' := by
  let post : PUnit.{u+1} → Pred := fun _ => ⊤
  rw [← WPPartial.wp_bot (m := m) (div_post := div_post) (div_pre := div_pre) post epost]
  rw [← WPPartial.wp_bot (m := m) (div_post := div_post) (div_pre := div_pre) post epost']
  exact WP.wp_monotone_epost h


theorem sup_mono' {Pred : Type w} [Assertion Pred] {P P' Q Q' : Pred}
    (hP : P ⊑ P') (hQ : Q ⊑ Q') : P ⊔ Q ⊑ P' ⊔ Q' :=
  join_mono hP hQ

public theorem wp_monotone [WPMonad m Pred EPred] [∀ γ, CCPO (m γ)]
    [∀ α, WP (e α) α Pred EPred] [WPPartial m Pred EPred div_post div_pre]
    {α : Type u} (x : FreerMonad e α) :
    ∀ (post post' : α → Pred) (epost epost' : EPred),
      epost ⊑ epost' → post ⊑ post' → wp (m := m) x post epost ⊑ wp (m := m) x post' epost' := by
  induction x with
  | ret val =>
    intro post post' epost epost' _ hpost
    exact hpost val
  | vis c g ih =>
    intro post post' epost epost' hepost hpost
    dsimp [wp]
    exact (WP.trans c).apply_mono (fun b => ih b post post' epost epost' hepost hpost) hepost
  | iter init g cont g_ih cont_ih =>
    intro post post' epost epost' hepost hpost
    simp only [wp]
    apply sup_mono'
    · apply iSup_mono; intro inv
      apply iSup_mono; intro stepPost
      refine meet_mono (meet_mono (meet_mono (meet_mono ?_ PartialOrder.rel_refl)
        PartialOrder.rel_refl) ?_) ?_
      · apply CompleteLattice.ofProp_mono
        intro h b
        exact PartialOrder.rel_trans (h b)
          (g_ih b (stepPost b) (stepPost b) epost epost' hepost
            (fun _ => PartialOrder.rel_refl))
      · apply CompleteLattice.ofProp_mono
        intro h b b'
        exact PartialOrder.rel_trans (h b b')
          (cont_ih b' post post' epost epost' hepost hpost)
      · apply CompleteLattice.ofProp_mono
        intro h b
        exact PartialOrder.rel_trans (h b) (div_pre_mono (m := m) (div_post := div_post) (div_pre := div_pre) hepost)
    · apply iSup_mono; intro inv
      apply iSup_mono; intro rel
      refine meet_mono (meet_mono ?_ PartialOrder.rel_refl) ?_
      · apply CompleteLattice.ofProp_mono
        intro h b
        exact PartialOrder.rel_trans (h b)
          (g_ih b _ _ epost epost' hepost (fun _ => PartialOrder.rel_refl))
      · apply CompleteLattice.ofProp_mono
        intro h b
        exact PartialOrder.rel_trans (h b)
          (cont_ih b post post' epost epost' hepost hpost)

@[instance_reducible]
public noncomputable def wpInst [WPMonad m Pred EPred] [∀ γ, CCPO (m γ)]
    [∀ α, WP (e α) α Pred EPred] [WPPartial m Pred EPred div_post div_pre] {α : Type u} :
    WP (FreerMonad e α) α Pred EPred where
  trans x := PredTrans.mk (wp (m := m) x) fun hpost hepost => wp_monotone x _ _ _ _ hepost hpost

public theorem wp_eq [WPMonad m Pred EPred] [∀ γ, CCPO (m γ)]
    [∀ α, WP (e α) α Pred EPred] [WPPartial m Pred EPred div_post div_pre] {α : Type u}
    (x : FreerMonad e α) (post : α → Pred) (epost : EPred) :
    Std.WP.wp (self := wpInst (m := m)) x post epost = wp (m := m) x post epost :=
  congrFun (congrFun PredTrans.apply_mk post) epost

/--
`WPMonad` structure for `FreerMonad e`, interpreted into `m`.

This is a `def` rather than an `instance`: the interpretation monad `m` does not occur in
`WPMonad (FreerMonad e) Pred EPred`, so instance search has no way to determine it (and hence
no way to determine the `WPPartial` `outParam`s `div_post`/`div_pre` either). Supply it
explicitly at use sites, e.g. `letI := wpMonadInst (m := m)`.
-/
@[instance_reducible]
public noncomputable def wpMonadInst [WPMonad m Pred EPred]
    [∀ γ, CCPO (m γ)] [∀ α, WP (e α) α Pred EPred]
    [WPPartial m Pred EPred div_post div_pre] :
    WPMonad (FreerMonad e) Pred EPred where
  toWP _ := wpInst (m := m)
  pure_le_wp_pure _ _ _ := by rw [wp_eq]; exact PartialOrder.rel_refl
  bind_le_wp_bind x f post epost := by
    simp only [wp_eq]
    induction x with
    | ret val =>
      simp [wp, Bind.bind, FreerMonad.bind, -join_le_iff, -le_meet_iff, -iSup_le_iff, -le_iInf_iff, -CompleteLattice.ofProp_le_eq_imp, -CompleteLattice.meet_ofProp_le_eq_imp, -CompleteLattice.ofProp_meet_le_eq_imp]
      rfl
    | vis x k k_ih =>
      simp [wp, Bind.bind, FreerMonad.bind, -join_le_iff, -le_meet_iff, -iSup_le_iff, -le_iInf_iff, -CompleteLattice.ofProp_le_eq_imp, -CompleteLattice.meet_ofProp_le_eq_imp, -CompleteLattice.ofProp_meet_le_eq_imp]
      exact (WP.trans x).apply_mono (fun s => k_ih s f) PartialOrder.rel_refl
    | iter init body k body_ih k_ih =>
      simp [wp, Bind.bind, FreerMonad.bind, -join_le_iff, -le_meet_iff, -iSup_le_iff, -le_iInf_iff, -CompleteLattice.ofProp_le_eq_imp, -CompleteLattice.meet_ofProp_le_eq_imp, -CompleteLattice.ofProp_meet_le_eq_imp] at *
      apply sup_mono'
      · apply iSup_mono; intro inv
        apply iSup_mono; intro stepPost
        refine meet_mono (meet_mono PartialOrder.rel_refl ?_) PartialOrder.rel_refl
        apply CompleteLattice.ofProp_mono
        intro h b b'
        exact PartialOrder.rel_trans (h b b') (k_ih b' f)
      · apply iSup_mono; intro inv
        apply iSup_mono; intro rel
        refine meet_mono PartialOrder.rel_refl ?_
        apply CompleteLattice.ofProp_mono
        intro h b
        exact PartialOrder.rel_trans (h b) (k_ih b f)

theorem soundness [WPMonad m Pred EPred] [HasInterpreter e m]
    [∀ γ, CCPO (m γ)] [MonoBind m] [∀ α, WP (e α) α Pred EPred] [LawfulEffWP e m Pred EPred]
    [WPPartial m Pred EPred div_post div_pre] (c : FreerMonad e α):
    wp (m := m) c post epost ⊑ Std.WP.wp c.interp post epost := by
      induction c with
      | ret val =>
        simp [FreerMonad.wp, FreerMonad.interp, -join_le_iff, -le_meet_iff, -iSup_le_iff, -le_iInf_iff, -CompleteLattice.ofProp_le_eq_imp, -CompleteLattice.meet_ofProp_le_eq_imp, -CompleteLattice.ofProp_meet_le_eq_imp]
        apply WPMonad.pure_le_wp_pure
      | vis x k k_ih =>
        simp [FreerMonad.wp, FreerMonad.interp, -join_le_iff, -le_meet_iff, -iSup_le_iff, -le_iInf_iff, -CompleteLattice.ofProp_le_eq_imp, -CompleteLattice.meet_ofProp_le_eq_imp, -CompleteLattice.ofProp_meet_le_eq_imp]
        apply PartialOrder.rel_trans; rotate_left
        apply WPMonad.bind_le_wp_bind
        apply PartialOrder.rel_trans
        · unfold Std.WP.wp
          apply LawfulEffWP.ewp_le_wp_interp (m := m) (Pred := Pred) x _ epost
          exact (fun b => (k b).wp (m := m) post epost)
        · apply WP.wp_monotone_post
          intro b
          apply k_ih
      | iter init f cont f_ih cont_ih =>
        rename_i β
        simp [FreerMonad.wp, FreerMonad.interp, -join_le_iff, -le_meet_iff, -iSup_le_iff, -le_iInf_iff, -CompleteLattice.ofProp_le_eq_imp, -CompleteLattice.meet_ofProp_le_eq_imp, -CompleteLattice.ofProp_meet_le_eq_imp]
        apply join_le
        · apply iSup_le; intro inv
          apply iSup_le; intro stepPost
          apply CompleteLattice.meet_ofProp_le; intro hdiv
          apply CompleteLattice.meet_ofProp_le; intro hdone
          apply CompleteLattice.meet_ofProp_le; intro hyield
          apply CompleteLattice.ofProp_meet_le; intro hbody
          let inv' : β ⊕ β → Pred := fun
            | .inl b => inv b
            | .inr b => wp (m := m) (cont b) post epost
          have hloop : Triple
              (Loop.forIn.loop (fun _ b => (f b).interp) init)
              (inv' (.inl init)) (fun b => inv' (.inr b)) epost := by
            apply Loop.forInLoop_partial (div_post := div_post) (div_pre := div_pre)
            · exact hdiv
            · intro b
              apply Triple.intro
              apply PartialOrder.rel_trans (hbody b)
              apply PartialOrder.rel_trans (f_ih b)
              apply WP.wp_monotone_post
              intro r
              cases r with
              | yield b' => exact hyield b b'
              | done b' => exact hdone b b'
          apply PartialOrder.rel_trans hloop.le_wp
          apply PartialOrder.rel_trans
          · exact WP.wp_monotone_post (fun b => cont_ih b)
          · exact WPMonad.bind_le_wp_bind _ _ post epost
        · apply iSup_le; intro inv
          apply iSup_le; intro rel
          apply CompleteLattice.meet_ofProp_le; intro hdone
          apply CompleteLattice.ofProp_meet_le; intro hbody
          have hloop : Triple
              (Loop.forIn.loop (fun _ b => (f b).interp) init)
              (inv (.yield init)) (fun b => inv (.done b)) epost := by
            apply Loop.forInLoop_total (rel := rel.1) (wf := rel.2)
            intro b
            apply Triple.intro
            exact PartialOrder.rel_trans (hbody b)
              (f_ih b)
          apply PartialOrder.rel_trans hloop.le_wp
          apply PartialOrder.rel_trans
          · apply WP.wp_monotone_post
            intro b
            exact PartialOrder.rel_trans (hdone b) (cont_ih b)
          · exact WPMonad.bind_le_wp_bind _ _ post epost

variable (m) in
/-- A triple for `x` under `wpMonadInst (m := m)`. -/
abbrev Triple {e : Type u → Type v'} [WPMonad m Pred EPred] [∀ γ, CCPO (m γ)]
    [∀ α, WP (e α) α Pred EPred] [WPPartial m Pred EPred div_post div_pre] {α : Type u}
    (x : FreerMonad e α) (pre : Pred) (post : α → Pred) (epost : EPred) : Prop :=
  letI := wpMonadInst (m := m) (e := e) (div_post := div_post) (div_pre := div_pre)
  Std.WP.Triple x pre post epost

end FreerMonad

end
