module

public import Velvet.Core.Loop.Iteration
public import Velvet.Core.Loop.PartialLoop
public import Velvet.Core.Partial.Defs
public import Std.WP
public import Init.Internal.Order.While

open Std.WP Lean.Order

universe u v w w'

@[expose] public section

namespace Loop

/-- Unfold: the loop guarantees at most what one iteration followed by the loop guarantees. -/
class LoopUnfold (m : Type u → Type v) (ρ : Type)
    {Pred : Type w} {EPred : Type w'} [Monad m] [Assertion Pred] [Assertion EPred]
    [WPMonad m Pred EPred] [ForIn m ρ Unit] : Prop where
  wp_unfold {β : Type u} {r : ρ} (b : β) (f : Unit → β → m (ForInStep β)) (Q : β → Pred) (E : EPred) :
    wp (ForIn.forIn r b f) Q E ⊑ wp (unrollOnce r b f) Q E

/-- Fold: one iteration followed by the loop guarantees at most what the loop guarantees. -/
class LoopFold (m : Type u → Type v) (ρ : Type)
    {Pred : Type w} {EPred : Type w'} [Monad m] [Assertion Pred] [Assertion EPred]
    [WPMonad m Pred EPred] [ForIn m ρ Unit] : Prop where
  wp_fold {β : Type u} {r : ρ} (b : β) (f : Unit → β → m (ForInStep β)) (Q : β → Pred) (E : EPred) :
    wp (unrollOnce r b f) Q E ⊑ wp (ForIn.forIn r b f) Q E

/-- An invariant proves the loop, which may diverge wherever the divergence precondition
`divergencePre einv` holds. -/
class LoopPartial (m : Type u → Type v) (ρ : Type)
    {Pred : Type w} {EPred : Type w'} [Monad m] [Assertion Pred] [Assertion EPred]
    [WPMonad m Pred EPred] [ForIn m ρ Unit] (divergencePre : outParam (EPred → Pred)) : Prop where
  partial_inv {β : Type u} {r : ρ} {init : β} {f : Unit → β → m (ForInStep β)} {einv : EPred}
    (inv exit : β → Pred) (hdiv : ∀ b, inv b ⊑ divergencePre einv)
    (step : ∀ b, inv b ⊑ wp (f () b) (ForInStep.elim exit inv) einv) :
    inv init ⊑ wp (ForIn.forIn r init f) exit einv

section Lemmas
variable {m : Type u → Type v} {Pred : Type w} {EPred : Type w'}
  [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
  {ρ : Type} [ForIn m ρ Unit] {r : ρ} {β : Type u}

theorem wp_cont_le_unrollOnce (b : β) (f : Unit → β → m (ForInStep β)) (Q : β → Pred) (E : EPred) :
    wp (f () b) (ForInStep.elim Q (fun b' => wp (ForIn.forIn r b' f) Q E)) E ⊑ wp (unrollOnce r b f) Q E :=
  PartialOrder.rel_trans (WP.wp_monotone_post fun x => by
      cases x with
      | yield v => exact PartialOrder.rel_refl
      | done v => exact WPMonad.pure_le_wp_pure v Q E) (WPMonad.bind_le_wp_bind _ _ _ _)

theorem LoopFold.of_eq
    (eq : ∀ (r : ρ) {β : Type u} (b : β) (f : Unit → β → m (ForInStep β)),
      ForIn.forIn r b f = unrollOnce r b f) : LoopFold m ρ where
  wp_fold b f Q E := by rw [eq _ b f]

theorem LoopUnfold.of_eq
    (eq : ∀ (r : ρ) {β : Type u} (b : β) (f : Unit → β → m (ForInStep β)),
      ForIn.forIn r b f = unrollOnce r b f) : LoopUnfold m ρ where
  wp_unfold b f Q E := by rw [eq _ b f]

/-- The total loop rule: an invariant, and a well-founded relation that every iteration descends, prove
the loop. By induction on the relation: one iteration leads to a state from which the loop is already
proved, and `wp_fold` puts the two together. -/
theorem LoopFold.total_inv [LoopFold m ρ] {init : β} {f : Unit → β → m (ForInStep β)} {einv : EPred}
    (inv exit : β → Pred) (rel : β → β → Prop) (wf : WellFounded rel)
    (step : ∀ b, inv b ⊑ wp (f () b) (ForInStep.elim exit (fun b' => inv b' ⊓ ⌜rel b' b⌝)) einv) :
    inv init ⊑ wp (ForIn.forIn r init f) exit einv := by
  refine wf.induction (C := fun b => inv b ⊑ wp (ForIn.forIn r b f) exit einv) init ?_
  intro b ih
  refine PartialOrder.rel_trans (step b) (PartialOrder.rel_trans (WP.wp_monotone_post ?_)
    (PartialOrder.rel_trans (wp_cont_le_unrollOnce b f exit einv) (LoopFold.wp_fold b f exit einv)))
  intro x
  cases x with
  | done v => exact PartialOrder.rel_refl
  | yield v =>
    exact PartialOrder.rel_trans meet_le_comm (CompleteLattice.ofProp_meet_le fun hlt => ih v hlt)

end Lemmas

section Instances
variable {m : Type u → Type v} {Pred : Type w} {EPred : Type w'}
  [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]

instance PartialLoop.instLoopFold [∀ α, CCPO (m α)] [MonoBind m] :
    LoopFold m PartialLoop :=
  LoopFold.of_eq fun _ _ _ _ => PartialLoop.forIn_mk_eq

instance PartialLoop.instLoopUnfold [∀ α, CCPO (m α)] [MonoBind m] :
    LoopUnfold m PartialLoop :=
  LoopUnfold.of_eq fun _ _ _ _ => PartialLoop.forIn_mk_eq

instance PartialLoop.instLoopPartial [∀ α, CCPO (m α)] [MonoBind m]
    {divergencePre : EPred → Pred} [WPAdmissible m divergencePre] :
    LoopPartial m PartialLoop divergencePre where
  partial_inv {β r init f einv} inv exit hdiv step := by
    let motive := fun (loop : β → m β) => ∀ b, inv b ⊑ wp (loop b) exit einv
    have hadm : admissible motive :=
      admissible_pi_apply (P := fun b (x : m β) => inv b ⊑ wp x exit einv) fun b =>
        WPAdmissible.admissible_wp (inv b) exit einv (hdiv b)
    refine forIn.loop.fixpoint_induct (f := f) (motive := motive) hadm ?_ init
    intro loop ih b
    refine PartialOrder.rel_trans (step b) (PartialOrder.rel_trans
      (WP.wp_monotone_post fun x => ?_) (WPMonad.bind_le_wp_bind (f () b) _ exit einv))
    cases x with
    | done v => exact WPMonad.pure_le_wp_pure v exit einv
    | yield v => exact ih v

instance _root_.Lean.Loop.instLoopFold [MonadTail m] : LoopFold m Lean.Loop :=
  LoopFold.of_eq fun _ _ _ _ => Lean.Loop.forIn_eq_of_monadTail

instance _root_.Lean.Loop.instLoopUnfold [MonadTail m] : LoopUnfold m Lean.Loop :=
  LoopUnfold.of_eq fun _ _ _ _ => Lean.Loop.forIn_eq_of_monadTail

end Instances

end Loop

end
