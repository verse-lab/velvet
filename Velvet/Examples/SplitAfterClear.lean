module

public import Velvet
public meta import Velvet

open Std.WP Lean.Order

namespace Velvet.Examples.SplitAfterClear

/-
`velvet_vcgen` splits an `if` program also after a hypothesis has been cleared and the goal split
by `constructor`, and when the hypothesis is kept or `n` is introduced first.
-/

/-- With `h` cleared, the program is split. -/
example (q : Nat → Option Bool)
    (h : (∀ n, ⦃ ⌜n % 2 = 0⌝ ⦄ q n ⦃ fun r => ⌜r = true⌝; fun _ => ⌜True⌝ ⦄) ∧ True) :
    (∀ n, ⦃ ⌜n % 2 = 1⌝ ⦄ (if n = 0 then pure true else do let r ← q (n - 1); pure !r)
        ⦃ fun r => ⌜r = false⌝; fun _ => ⌜True⌝ ⦄) ∧ True := by
  have h1 := h.1
  clear h
  constructor
  · velvet_vcgen with finish
  · trivial

/-- Without `clear h`, the program is split. -/
example (q : Nat → Option Bool)
    (h : (∀ n, ⦃ ⌜n % 2 = 0⌝ ⦄ q n ⦃ fun r => ⌜r = true⌝; fun _ => ⌜True⌝ ⦄) ∧ True) :
    (∀ n, ⦃ ⌜n % 2 = 1⌝ ⦄ (if n = 0 then pure true else do let r ← q (n - 1); pure !r)
        ⦃ fun r => ⌜r = false⌝; fun _ => ⌜True⌝ ⦄) ∧ True := by
  have h1 := h.1
  constructor
  · velvet_vcgen with finish
  · trivial

/-- With `n` introduced before `velvet_vcgen`, the program is split. -/
example (q : Nat → Option Bool)
    (h : (∀ n, ⦃ ⌜n % 2 = 0⌝ ⦄ q n ⦃ fun r => ⌜r = true⌝; fun _ => ⌜True⌝ ⦄) ∧ True) :
    (∀ n, ⦃ ⌜n % 2 = 1⌝ ⦄ (if n = 0 then pure true else do let r ← q (n - 1); pure !r)
        ⦃ fun r => ⌜r = false⌝; fun _ => ⌜True⌝ ⦄) ∧ True := by
  have h1 := h.1
  clear h
  constructor
  · intro n
    velvet_vcgen with finish
  · trivial

end Velvet.Examples.SplitAfterClear
