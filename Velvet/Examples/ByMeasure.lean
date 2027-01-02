module

public import Velvet
public meta import Velvet

open Std.WP

namespace Velvet.Examples.ByMeasure

/-! State-only measure on a bare `Triple`. -/
def drain : StateT Nat DivM Unit := do
  let s ← get
  if s = 0 then pure () else
    set (s - 1)
    drain
partial_fixpoint

example : Triple drain (fun _ => True) (fun _ s => s = 0) False := by
  apply Triple.by_measure (fun s : Nat => s); intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [drain]
    velvet_vcgen [ih] with finish

/-! State-only measure on a `method rec` with a precondition. -/
method rec drainM returns (res : Unit) in StateT Nat DivM
  requires (s : Nat) => s < 100
  signals False
  ensures (s : Nat) => s = 0
do
  let s ← get
  if s = 0 then pure () else
    set (s - 1)
    drainM

prove_correct drainM by
  apply Triple.by_measure (fun s : Nat => s); intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [drainM]
    velvet_vcgen [ih] with finish

/-! Changing parameter (`n + 1`) while the state decreases: use `generalizing n`. -/
method rec bounce (n : Nat) returns (res : Nat) in StateT Nat DivM
  requires (s : Nat) => True
  signals False
  ensures (s : Nat) => s = 0 ∧ res ≥ n
do
  let s ← get
  if s = 0 then return n else
    set (s - 1)
    bounce (n + 1)

prove_correct bounce by
  intro n
  apply Triple.by_measure (fun s : Nat => s); intro k
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    rw [bounce]
    velvet_vcgen [ih] with finish

/-! Mixed lexicographic `(n, s)` measure combining an argument and the state. -/
method rec lexi (n : Nat) returns (res : Unit) in StateT Nat DivM
  requires (s : Nat) => True
  signals False
  ensures (s : Nat) => s = 0
do
  let s ← get
  if s = 0 then
    if n = 0 then pure ()
    else
      set 5
      lexi (n - 1)
  else
    set (s - 1)
    lexi n

prove_correct lexi by
  intro n
  apply Triple.by_measure (fun s : Nat => (n, s)); intro k
  induction k using (WellFoundedRelation.wf (α := Nat × Nat)).induction generalizing n with
  | h k ih =>
    rcases k with ⟨a, b⟩
    rw [lexi]
    velvet_vcgen [ih] with finish

end Velvet.Examples.ByMeasure
