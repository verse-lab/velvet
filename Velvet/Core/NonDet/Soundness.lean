module

public import Velvet.Core.NonDet.Run
public import Velvet.Core.NonDet.WP
public import Velvet.Core.Loop.Specs
public import Velvet.Core.Partial

open Std.WP Lean.Order

universe u v w z

@[expose] public section

namespace Soundness.DemonicChoice

variable {m : Type u → Type v} {Pred : Type w} {EPred : Type z}
variable {divergencePre : EPred → Pred}
variable [Monad m] [ComputableBot m] [∀ γ, CCPO (m γ)] [MonoBind m]
variable [LawfulComputableBot m]
variable [Assertion Pred] [∀ P : Pred, PreservesSup (meet P)] [Assertion EPred] [WPMonad m Pred EPred]
variable [WPAdmissible m divergencePre]

/-- Demonic nondeterministic execution refines the unified logical WP for any
exceptional postcondition. Empty choices reduce to `divergencePre epost`; loops are
justified by either divergence-safe fixed-point induction or a well-founded
relation. -/
public theorem ExtractNonDet.extract_refines_wp {α : Type u}
    (s : DemonicT m α) (post : α → Pred) (epost : EPred) :
    NonDetT.wp s post epost ⊑ Std.WP.wp s.run post epost := by
  induction s with
  | pure x =>
      simp only [NonDetT.wp, NonDetT.run_pure]
      exact WPMonad.pure_le_wp_pure x post epost
  | vis c f ih =>
      simp only [NonDetT.wp, NonDetT.run_vis]
      apply PartialOrder.rel_trans
      · exact WP.wp_monotone_post (fun b => ih b post)
      · exact WPMonad.bind_le_wp_bind c (fun b => (f b).run) post epost
  | @pickCont α τ p wf f ih =>
      simp only [NonDetT.wp, choice_demonic, NonDetT.run_pickCont]
      split
      · rename_i hfind
        have hnone : ∀ x, ¬p x := Findable.find_none (p := p) (by simpa using hfind)
        have hexists : ¬∃ x, p x := by simpa using hnone
        have heq : (⌜¬ ∃ x, p x⌝ : Pred) = ⊤ := by simp [hexists]
        rw [WPAdmissible.wp_computableBot, heq, top_himp]
        exact meet_le_left _ _
      · rename_i x hx
        have hp : p x := Findable.find_some_p hx
        apply PartialOrder.rel_trans (meet_le_right _ _)
        exact PartialOrder.rel_trans
          (iInf_le (i := (⟨x, hp⟩ : {a // p a}))
            (fun a => NonDetT.wp (f a.val) post epost))
          (ih x post)
  | @repeatCont α β init f cont f_ih cont_ih =>
      simp only [NonDetT.wp]
      apply join_le
      · apply iSup_le; intro inv
        apply iSup_le; intro stepPost
        apply CompleteLattice.meet_ofProp_le; intro hdiv
        apply CompleteLattice.meet_ofProp_le; intro hdone
        apply CompleteLattice.meet_ofProp_le; intro hyield
        apply CompleteLattice.ofProp_meet_le; intro hbody
        rw [NonDetT.run_repeatCont]
        have hloop : Triple
            (Loop.forIn.loop (fun _ b => (f b).run) init)
            (inv init) (fun b => NonDetT.wp (cont b) post epost) epost :=
          ⟨Loop.LoopPartial.partial_inv (m := m) (r := Loop.PartialLoop.mk) (f := fun _ b => (f b).run)
            inv _ hdiv fun b => PartialOrder.rel_trans (hbody b) (PartialOrder.rel_trans (f_ih b _)
              (WP.wp_monotone_post fun r => by
                cases r with
                | yield b' => exact hyield b b'
                | done b' => exact hdone b b'))⟩
        apply PartialOrder.rel_trans hloop.le_wp
        apply PartialOrder.rel_trans
        · exact WP.wp_monotone_post (fun b => cont_ih b post)
        · exact WPMonad.bind_le_wp_bind _ _ post epost
      · apply iSup_le; intro inv
        apply iSup_le; intro rel
        apply CompleteLattice.meet_ofProp_le; intro hdone
        apply CompleteLattice.ofProp_meet_le; intro hbody
        rw [NonDetT.run_repeatCont]
        have hloop : Triple
            (Loop.forIn.loop (fun _ b => (f b).run) init)
            (inv (.yield init)) (fun b => inv (.done b)) epost :=
          ⟨Loop.LoopFold.total_inv (m := m) (r := Loop.PartialLoop.mk) (f := fun _ b => (f b).run)
            (fun b => inv (.yield b)) (fun b => inv (.done b)) rel.1 rel.2 fun b =>
            PartialOrder.rel_trans (hbody b) (PartialOrder.rel_trans (f_ih b _)
              (WP.wp_monotone_post fun r => by cases r <;> exact PartialOrder.rel_refl))⟩
        apply PartialOrder.rel_trans hloop.le_wp
        apply PartialOrder.rel_trans
        · apply WP.wp_monotone_post
          intro b
          exact PartialOrder.rel_trans (hdone b) (cont_ih b post)
        · exact WPMonad.bind_le_wp_bind _ _ post epost

/-- Demonic Hoare triples are preserved by deterministic execution. This covers both partial and
total correctness: in `DemonicT Option`, a triple proved with `signals False` gives a run that is
never `none`, so it terminates and every choice finds a value; with `signals True`, the run may be
`none`. -/
public theorem ExtractNonDet.extract_refines {α : Type u}
    {pre : Pred} {s : DemonicT m α} {post : α → Pred} {epost : EPred} :
    Triple s pre post epost → Triple s.run pre post epost := by
  intro tr
  have h := tr.le_wp
  rw [NonDetT.wp_eq] at h
  exact Triple.intro (PartialOrder.rel_trans h (ExtractNonDet.extract_refines_wp s post epost))

end Soundness.DemonicChoice

end
