module

public import Std.WP

open Std.WP Std.WP.Assertion Lean.Order

@[expose] public section

universe u₁ v₁ w₁ v w w₂

attribute [vcgen_simp] NondetFun.evalsTo_apply NondetFun.evalsTo_pure

/-- Pin a state-dependent expression `μ` to a logical variable `k` via `Std.WP.NondetFun`, so
standard Lean induction (`Nat.strongRecOn`, `WellFoundedRelation.wf.induction`, with `generalizing`
as needed) can prove total correctness when what decreases is in the state or mixes arguments and
state. -/
theorem Std.WP.Triple.by_measure {Prog : Type u₁} {Val : Type v₁} {Pred : Type w₁}
    {Fun : Type v} {α : Type w} {EPosts : Type w₂}
    [Assertion Pred] [Assertion EPosts] [WP Prog Val Pred EPosts]
    [NondetFun Pred Fun α] [∀ P : Pred, PreservesSup (meet P)]
    {c : Prog} {P : Pred} {Q : Val → Pred} {E : EPosts} (μ : Fun)
    (h : ∀ k, Triple c (NondetFun.EvalsTo μ k ⊓ P) Q E) : Triple c P Q E :=
  ⟨NondetFun.le_of_total_le μ (iSup_le _ _ fun k => (h k).le_wp)⟩

end
