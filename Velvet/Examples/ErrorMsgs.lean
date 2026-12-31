module

public import Velvet
public meta import Velvet

open Std.WP Named Loop Specs Lean.Order

/-
# Error message examples

These commands intentionally fail and use `#guard_msgs` to pin the exact error message. If an
error message regresses (text, location, or when it fires), this file fails to build.
-/

/- In total correctness, `while` must carry a `decreasing` clause. -/
/-- error: `while` requires a `decreasing` clause in total correctness; add `decreasing <measure>` or use partial correctness -/
#guard_msgs in
method badWhileVelvet (n : Nat) returns (res : Nat)
  requires True
  ensures res = 0
do
  let mut i := 0
  while i < n
    invariant True
  do
    i := i + 1
  return 0

/- Invariant referencing loop cursor variable without `done_with`. -/
/--
error: Loop invariant 'bad_inv' references loop cursor variable 'i'.
Cursor-dependent invariants require an explicit 'done_with' clause because 'i' is not in scope after the loop terminates.
Hint: Add 'done_with <tag>: <exit_condition>' specifying what holds when the loop finishes.
-/
#guard_msgs in
method badForVelvetCursor (n : Nat) returns (res : Nat)
  requires True
  ensures res = n
do
  let mut x := 0
  for i in 0...n
    invariant bad_inv: x = i
  do
    x := x + 1
  return x

/- Multiple invariants where one references loop cursor variable without `done_with`. -/
/--
error: Loop invariant 'cursor_dep' references loop cursor variable 'i'.
Cursor-dependent invariants require an explicit 'done_with' clause because 'i' is not in scope after the loop terminates.
Hint: Add 'done_with <tag>: <exit_condition>' specifying what holds when the loop finishes.
-/
#guard_msgs in
method badForVelvetMultiInv (n : Nat) returns (res : Nat)
  requires True
  ensures res = n
do
  let mut x := 0
  for i in 0...n
    invariant state_ok: x ≥ 0
    invariant cursor_dep: x = i
  do
    x := x + 1
  return x

/- Invariant referencing `__rest` without `done_with`. -/
/--
error: Loop invariant 'rest_check' references '__rest'.
Suffix-dependent invariants require an explicit 'done_with' clause because there are no remaining elements after the loop terminates.
Hint: Add 'done_with <tag>: <exit_condition>' specifying what holds when the loop finishes.
-/
#guard_msgs in
method badForVelvetRest (xs : List Nat) returns (res : Nat)
  requires True
  ensures res = 0
do
  let mut x := 0
  for elem in xs
    invariant rest_check: __rest.length ≥ 0
  do
    x := x + elem
  return x

/- Invariant referencing `__pref` without `done_with`. -/
/--
error: Loop invariant 'pref_check' references '__pref'.
Prefix-dependent invariants require an explicit 'done_with' clause specifying what holds when the loop finishes.
Hint: Add 'done_with <tag>: <exit_condition>' specifying what holds when the loop finishes.
-/
#guard_msgs in
method badForVelvetPref (xs : List Nat) returns (res : Nat)
  requires True
  ensures res = 0
do
  let mut x := 0
  for elem in xs
    invariant pref_check: __pref.length ≥ 0
  do
    x := x + elem
  return x

/- Explicit `set_option velvet.semantics.termination "total"` without `decreasing`. -/
/-- error: `while` requires a `decreasing` clause in total correctness; add `decreasing <measure>` or use partial correctness -/
#guard_msgs in
set_option velvet.semantics.termination "total" in
method badWhileExplicitTotal (n : Nat) returns (res : Nat)
  requires True
  ensures res = 0
do
  let mut i := 0
  while i < n
    invariant True
  do
    i := i + 1
  return 0

/- Partial correctness while loop in a monad stack lacking a partial-loop instance. -/
@[expose] public def NoCCPOMonad (α : Type) : Type := Option α
public instance : Monad NoCCPOMonad := inferInstanceAs (Monad Option)
public instance : WPMonad NoCCPOMonad Prop (Unit → Prop) := inferInstanceAs (WPMonad Option Prop (Unit → Prop))

/--
error: failed to synthesize instance of type class
  ForIn NoCCPOMonad PartialLoop Unit

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
set_option velvet.semantics.termination "partial" in
method badWhileNoCCPO (n : Nat) returns (res : Nat) in NoCCPOMonad
  requires True
  signals (_ : Unit) => True
  ensures res = 0
do
  let mut i := 0
  while i < n
    invariant True
  do
    i := i + 1
  return 0

/- Partial correctness while loop in a monad with CCPO & MonoBind but lacking WPAdmissible instance. -/
@[expose] public def NoWPAdmissibleMonad (α : Type) : Type := Option α
public instance : Monad NoWPAdmissibleMonad := inferInstanceAs (Monad Option)
public instance : WPMonad NoWPAdmissibleMonad Prop (Unit → Prop) := inferInstanceAs (WPMonad Option Prop (Unit → Prop))
public instance (α : Type) : CCPO (NoWPAdmissibleMonad α) := inferInstanceAs (CCPO (Option α))
public instance : MonoBind NoWPAdmissibleMonad where
  bind_mono_left := MonoBind.bind_mono_left (m := Option)
  bind_mono_right := MonoBind.bind_mono_right (m := Option)

set_option velvet.semantics.termination "partial" in
method badWhileNoWPAdmissible (n : Nat) returns (res : Nat) in NoWPAdmissibleMonad
  requires True
  signals (_ : Unit) => True
  ensures res = 0
do
  let mut i := 0
  while i < n
    invariant True
  do
    i := i + 1
  return 0

/--
error: No spec applicable to program Gadget.whileLoopPartial 0
  (fun __u __s =>
    have i := __s;
    if h_loop : i < n✝ then
      have i := i + 1;
      pure (ForInStep.yield i)
    else pure (ForInStep.done i))
  (fun i => ⌜⟪invariant1 : True⟫⌝)
  none in monad NoWPAdmissibleMonad. Candidates were [SpecProof.global Loop.Spec.whileLoopPartial].
-/
#guard_msgs in
prove_correct badWhileNoWPAdmissible by
  velvet_vcgen [badWhileNoWPAdmissible] with finish

/- Signals with multiple binders when no `in` monad stack is provided. -/
/-- error: expected exactly one explicit binder in `signals` when no `in` monad stack is given, got 2 -/
#guard_msgs in
method badSignalsTwoBinders returns (res : Nat)
  requires True
  signals (e1 : String) (e2 : Nat) => e1 = "boom"
  ensures res = 0
do
  return 0

/- A bare signal describes the final divergence channel of an inferred stack. -/
/-- error: a binderless `signals` clause describes divergence and must be last -/
#guard_msgs in
method badSignalOrder returns (res : Nat)
  signals True
  signals (e : String) => e = "boom"
  ensures True
do
  return 0

/- Signals with untyped binder when no `in` monad stack is provided. -/
/-- error: expected a typed binder `(x : T)` in `signals` when no `in` monad stack is given -/
#guard_msgs in
method badSignalsUntyped returns (res : Nat)
  requires True
  signals (e) => e = "boom"
  ensures res = 0
do
  return 0

/- A clause must take the arguments of the monad's assertions: here, the state. -/
/-- error: `requires1` must take 1 argument (Nat), but takes none -/
#guard_msgs in
method badRequiresNoState (x : Nat) returns (res : Nat) in StateM Nat
  requires x > 0
  ensures (s : Nat) => res = x
do
  return x

/-- error: `pos` must take 1 argument (Nat), but takes none -/
#guard_msgs in
method badNamedRequiresNoState (x : Nat) returns (res : Nat) in StateM Nat
  requires pos: x > 0
  ensures (s : Nat) => res = x
do
  return x

/-- error: `ensures1` must take 1 argument (Nat), but takes none -/
#guard_msgs in
method badEnsuresNoState (x : Nat) returns (res : Nat) in StateM Nat
  requires (s : Nat) => x > 0
  ensures res = x
do
  return x

/-- error: `requires1` must take 1 argument (Nat), but takes 2 -/
#guard_msgs in
method badRequiresTwoStates (x : Nat) returns (res : Nat) in StateM Nat
  requires (s : Nat) (t : Nat) => s = t
  ensures (s : Nat) => res = x
do
  return x

/--
error: argument 1 of `requires1` has type
  Bool
but should have type
  Nat
-/
#guard_msgs in
method badRequiresStateType (x : Nat) returns (res : Nat) in StateM Nat
  requires (s : Bool) => s = true
  ensures (s : Nat) => res = x
do
  return x

/--
error: argument 1 of `signals1` has type
  Nat
but should have type
  String
-/
#guard_msgs in
method badSignalsType (x : Nat) returns (res : Nat) in Except String
  signals (e : Nat) => e = 0
  ensures res = x
do
  return x

/- The number of `signals` clauses must match the monad's exceptions. -/
/-- error: too many `signals` clauses -/
#guard_msgs in
method badSignalsTooMany (x : Nat) returns (res : Nat) in Except String
  signals (e : String) => e = ""
  signals (e : String) => e = ""
  ensures res = x
do
  return x

/--
error: missing a `signals` clause for
  Unit → Prop
-/
#guard_msgs in
method badSignalsMissing (x : Nat) returns (res : Nat) in ExceptT String (StateT Nat Option)
  requires (s : Nat) => True
  signals (e : String) (s : Nat) => e = "bad"
  ensures (s : Nat) => res = x
do
  return x

/- `Option` failure has type `Unit → Prop`, so `signals False` without a `Unit` binder is rejected. -/
/-- error: `signals1` must take 1 argument (Unit), but takes none -/
#guard_msgs in
method badSignalsOptionNoBinder (x : Nat) returns (res : Nat) in Option
  signals False
  ensures res = x
do
  return x

#guard_msgs in
method okSignalsOption (x : Nat) returns (res : Nat) in Option
  signals (_ : Unit) => False
  ensures res = x
do
  return x

/- A failing clause is reported on the clause, also when it is an equation or a conjunction. -/
/--
@ +3:20...31
error: `finish` has failed
-/
#guard_msgs (positions := true, substring := true) in
set_option velvet.verifyOnDefinition true in
method badEqClause (n : Nat) returns (res : Nat)
  ensures wrong_eq: res = n + 1
do
  return n

/--
@ +3:21...35
error: `finish` has failed
-/
#guard_msgs (positions := true, substring := true) in
set_option velvet.verifyOnDefinition true in
method badAndClause (n : Nat) returns (res : Nat)
  ensures wrong_and: res > n ∧ True
do
  return n

/--
@ +3:16...33
error: `finish` has failed
-/
#guard_msgs (positions := true, substring := true) in
set_option velvet.verifyOnDefinition true in
method badAndBoth (n : Nat) returns (res : Nat)
  ensures both: res > n ∧ res < n
do
  return n

method badEqClauseProof (n : Nat) returns (res : Nat)
  ensures wrong_eq: res = n + 1
do
  return n

/--
@ +0:20...31
error: `finish` has failed
-/
#guard_msgs (positions := true, substring := true) in
prove_correct badEqClauseProof by
  velvet_vcgen [badEqClauseProof] with finish

/- Partial correctness loop in `Option` with `signals (_ : Unit) => False` fails intrinsic verification.
   The while loop without a decreasing measure allows divergence (`divergence_post Option` is `True`),
   which contradicts the contract's promise that failure/divergence never happens (`signals (_ : Unit) => False`). -/
/-- error: `finish` has failed, use `+verbose` to obtain diagnostic information -/
#guard_msgs in
set_option velvet.semantics.termination "partial" in
set_option velvet.verifyOnDefinition true in
method badSignalsPartialOption (n : Nat) returns (res : Nat) in Option
  requires True
  signals (_ : Unit) => False
  ensures res = n
do
  let mut i := 0
  while (i < n)
    invariant i_le : i ≤ n
  do
    i := i + 1
  return i

/- `fixpoint_induction` needs a method defined by `partial_fixpoint`. -/
method notRec (n : Nat) returns (res : Nat)
  ensures res = n
do
  return n

/-- error: fixpoint_induction: `notRec` is not defined by `partial_fixpoint` -/
#guard_msgs in
prove_correct notRec by
  fixpoint_induction notRec
