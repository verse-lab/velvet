module

public import Std.WP
public import Velvet.Core.ComputableBot.Defs

open Std.WP Lean.Order

universe u v w w'

/-- Maps an exceptional postcondition `E` to `divergencePre E : Pred`, the precondition under
which a diverging program satisfies `E` (`E` for `DivM`, `fun _ => E` for `StateT σ DivM`, `False`
for `Id`). Kept separate from `WPAdmissible` so monads that cannot diverge (like `Id`, which has
no `CCPO`) can still state `divergencePre := fun _ => False` and have that fact used by loops and
nondeterminism. -/
public class WPDivergence (m : Type u → Type v) {Pred : Type w} {EPred : Type w'}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred]
    (divergencePre : outParam (EPred → Pred)) : Prop where
  mono {E E' : EPred} : E ⊑ E' → divergencePre E ⊑ divergencePre E'

/-- Connects a monad's divergence element `⊥` to `wp`, so fixpoint induction (the theory behind
Lean's `partial_fixpoint`) can prove partial correctness for loops and recursive functions. -/
public class WPAdmissible (m : Type u → Type v) {Pred : Type w} {EPred : Type w'}
    [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred] [∀ α, CCPO (m α)]
    (divergencePre : outParam (EPred → Pred)) : Prop where
  /-- The weakest precondition of immediate divergence (`⊥`) is `divergencePre E`. -/
  wp_bot {α : Type u} (Q : α → Pred) (E : EPred) : wp (Lean.Order.bot : m α) Q E = divergencePre E
  /-- If `P ⊑ wp x Q E` holds for every approximation of a loop or recursive function, it holds
  for the limit too (so fixpoint induction applies). Needs `hdiv : P ⊑ divergencePre E` for the
  base case `x = ⊥`, where `wp ⊥ Q E = divergencePre E`. -/
  admissible_wp {α : Type u} (P : Pred) (Q : α → Pred) (E : EPred) (hdiv : P ⊑ divergencePre E) :
    admissible (fun x : m α => P ⊑ wp x Q E)

namespace WPAdmissible

variable {m : Type u → Type v} {Pred : Type w} {EPred : Type w'} {divergencePre : EPred → Pred}
  [Monad m] [Assertion Pred] [Assertion EPred] [WPMonad m Pred EPred] [∀ α, CCPO (m α)]
  [WPAdmissible m divergencePre]

public instance : WPDivergence m divergencePre where
  mono h := by
    have := WP.wp_monotone_epost (x := (Lean.Order.bot : m PUnit)) (post := fun _ => ⊤) h
    rwa [wp_bot, wp_bot] at this

public theorem wp_computableBot [ComputableBot m] [LawfulComputableBot m] {α : Type u} (Q : α → Pred) (E : EPred) :
    wp (ComputableBot.bot : m α) Q E = divergencePre E := by
  rw [LawfulComputableBot.bot_eq, wp_bot]

public theorem admissible_triple {α : Type u} (P : Pred) (Q : α → Pred) (E : EPred)
    (hdiv : P ⊑ divergencePre E) : admissible (fun x : m α => ⦃ P ⦄ x ⦃ Q ; E ⦄) := by
  rw [show (fun x : m α => ⦃ P ⦄ x ⦃ Q ; E ⦄) = fun x => P ⊑ wp x Q E from
    funext fun _ => propext ⟨Triple.le_wp, Triple.intro⟩]
  exact admissible_wp P Q E hdiv

end WPAdmissible
