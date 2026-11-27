module

public import Lean.Elab.Tactic.VCGen.RIntroAttr

public section

/-- An empty loop state leaves no hypothesis: `∀ u : PUnit, G u` becomes `G ⟨⟩`. -/
@[vcgen_rintro]
theorem PUnit.forall_intro {G : PUnit → Prop} (h : G ⟨⟩) : ∀ u, G u :=
  fun ⟨⟩ => h
