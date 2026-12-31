module

public import Velvet
public meta import Velvet

open Std.WP Lean.Order

namespace Velvet.Examples.NonDet

/-- Demonic extraction preserves triples for every exceptional postcondition,
including both partial- and total-correctness endpoints. -/
example {α : Type} (s : DemonicT Option α) (pre : Prop)
    (post : α → Prop) (epost : Unit → Prop) (h : Triple s pre post epost) :
    Triple s.run pre post epost := by
  exact Soundness.DemonicChoice.ExtractNonDet.extract_refines h

/- ============================================================================
   1. Basic Demonic Choice (`DemonicT Option`)
   ============================================================================ -/

method pickGreater (inp : Nat) returns (res : Nat) in DemonicT Option
  signals False
  ensures res > inp + 10
do
  let (ans : Nat) :| ans > inp + 200
  return ans

prove_correct pickGreater by
  velvet_vcgen [pickGreater]
  case signals1 =>
    rename_i inp hnone
    exact hnone ⟨inp + 201, by omega⟩
  case ensures1 => grind

/-- Extraction evaluates the choice constructively using `findNat`: `10 + 200 = 210` -> `some 211`. -/
example : (pickGreater 10).run = some 211 := by native_decide

/-- Non-deterministic choice specifying an explicit finder via `using`. -/
method pickWithCustomHint (inp : Nat) returns (res : Nat) in DemonicT Option
  signals False
  ensures res = inp + 42
do
  let (ans : Nat) :| ans = inp + 42 using (Findable.ofFn (fun _ => some (inp + 42)) (by simp) (by rintro _ ⟨⟩; rfl))
  return ans

prove_correct pickWithCustomHint by
  velvet_vcgen [pickWithCustomHint] with finish

example : (pickWithCustomHint 10).run = some 52 := by native_decide

/-- Non-deterministic choice specifying an explicit `Findable` instance via `using`. -/
method pickWithExplicitInstance (inp : Nat) returns (res : Nat) in DemonicT Option
  signals False
  ensures res = inp + 1
do
  let (ans : Nat) :| ans = inp + 1 using (inferInstanceAs (Findable (fun a => a = inp + 1)))
  return ans

prove_correct pickWithExplicitInstance by
  velvet_vcgen [pickWithExplicitInstance] with finish

example : (pickWithExplicitInstance 10).run = some 11 := by native_decide

-- Multiple consecutive non-deterministic choices in sequence.
method pickTwoSum (target : Nat) returns (res : Nat) in DemonicT Option
  signals False
  ensures ensures_sum : res = target + 5
do
  let (a : Nat) :| a = target
  let (b : Nat) :| b = 5
  return a + b

prove_correct pickTwoSum by
  velvet_vcgen [pickTwoSum]
  case signals1 =>
    rename_i target hnone
    exact hnone ⟨target, rfl⟩
  case signals1 =>
    have : ∃ b : Nat, b = 5 := ⟨5, rfl⟩
    contradiction
  case ensures_sum => grind

example : (pickTwoSum 10).run = some 15 := by native_decide

-- Demonic choice combined with `NonDetT.assume`.
method pickDemonicWithAssume (n : Nat) returns (res : Nat) in DemonicT Option
  requires n_pos : n > 0
  signals False
  ensures ensures_bound : res ≥ n
do
  let (x : Nat) :| x ≥ n
  assume' (x ≥ n)
  return x

prove_correct pickDemonicWithAssume by
  velvet_vcgen [pickDemonicWithAssume]
  case signals1 =>
    rename_i n hnone
    exact hnone ⟨n, Nat.le_refl n⟩
  case signals1 =>
    rename_i n x hnone
    exact hnone x.property
  case ensures_bound => grind

example : (pickDemonicWithAssume 7).run = some 7 := by native_decide

-- Conditional non-deterministic choice based on branching control flow.
method pickBranch (flag : Bool) (x : Nat) returns (res : Nat) in DemonicT Option
  signals False
  ensures branch_true : flag = true → res > x
  ensures branch_false : flag = false → res = 0
do
  if flag then
    let (y : Nat) :| y > x + 10
    return y
  else
    return 0

prove_correct pickBranch by
  velvet_vcgen [pickBranch]
  case signals1 =>
    rename_i flag x hnone
    exact hnone ⟨x + 11, by omega⟩
  case branch_true => grind
  case branch_false => grind
  case branch_true => grind

example : (pickBranch true 5).run = some 16 := by native_decide
example : (pickBranch false 5).run = some 0 := by native_decide

/- ============================================================================
   2. Finite Domain Search (`Finitary`)
   ============================================================================ -/

method pickSquare (n : Nat) returns (res : Nat) in DemonicT Option
  signals False
  ensures res * res = 16
do
  let (x : Fin 10) :| x.val * x.val = 16
  return x.val

prove_correct pickSquare by
  velvet_vcgen [pickSquare]
  case signals1 =>
    have : ∃ x : Fin 10, x.val * x.val = 16 := ⟨4, by decide⟩
    contradiction
  case ensures1 => grind

example : (pickSquare 0).run = some 4 := by native_decide

/- ============================================================================
   3. Loops in Demonic Non-Determinism (`DemonicT Option`)
   ============================================================================ -/

method loopDemonic (n : Nat) returns (res : Nat) in DemonicT Option
  signals False
  ensures res = n
do
  let mut i : Nat := 0
  while loop_cond : i < n
    invariant inv_i : i ≤ n
    decreasing by_rem : n - i
    done_with h_done : i = n
  do
    i := i + 1
  return i

prove_correct loopDemonic by
  velvet_vcgen [loopDemonic]
  case inv_i => grind
  case inv_i => grind
  case inv_i => grind
  case by_rem => grind
  case h_done => grind
  case ensures1 => grind

example : (loopDemonic 5).run = some 5 := by native_decide

-- For positive `n`, the only permitted choice is `step = 0`, so this loop
-- actually diverges. Partial correctness can therefore prove an unreachable
-- normal postcondition.
set_option velvet.semantics.termination "partial" in
method zeroStepForever (n : Nat) returns (res : Nat) in DemonicT Option
  requires positive : 0 < n
  signals divergence_allowed : True
  ensures unreachable : False
do
  let mut i : Nat := 0
  while running : i < n
    invariant positive : 0 < n
    invariant stuck : i = 0
    done_with reached : i = n
  do
    let (step : Nat) :| step = 0
    i := i + step
  return i

set_option velvet.semantics.termination "partial" in
prove_correct zeroStepForever by
  velvet_vcgen [zeroStepForever] with finish

-- The extracted finder always chooses `step = 0`, so for `n > 0` this loop
-- stutters forever. Its partial specification only describes terminating runs.
set_option velvet.semantics.termination "partial" in
method stutteringLoop (n : Nat) returns (res : Nat) in DemonicT Option
  signals divergence_allowed : True
  ensures reached_end : res = n
do
  let mut i : Nat := 0
  while running : i < n
    invariant bounded : i ≤ n
    done_with reached : i = n
  do
    let (step : Nat) :| step ≤ 1
    i := i + step
  return i

set_option velvet.semantics.termination "partial" in
prove_correct stutteringLoop by
  velvet_vcgen [stutteringLoop] with finish

/-- A loop with non-deterministic choice inside the loop body. -/
method loopWithChoice (n : Nat) returns (res : Nat) in DemonicT Option
  signals False
  ensures res ≥ n
do
  let mut i : Nat := 0
  while loop_cond : i < n
    invariant inv_i : i ≤ n
    decreasing by_rem : n - i
    done_with h_done : i = n
  do
    let (step : Nat) :| step = 1
    i := i + step
  return i

prove_correct loopWithChoice by
  velvet_vcgen [loopWithChoice] with finish

example : (loopWithChoice 10).run = some 10 := by native_decide

/-- A bounded accumulator loop choosing step sizes ≤ 2 non-deterministically. -/
method loopAccum (n : Nat) returns (res : Nat) in DemonicT Option
  signals False
  ensures res ≤ n * 2
do
  let mut cur : Nat := 0
  let mut i : Nat := 0
  while loop_cond : i < n
    invariant inv_i : i ≤ n ∧ cur ≤ i * 2
    decreasing by_rem : n - i
    done_with h_done : i = n
  do
    let (step : Nat) :| step ≤ 2
    cur := cur + step
    i := i + 1
  return cur

prove_correct loopAccum by
  velvet_vcgen [loopAccum]
  case signals1 =>
    have : ∃ step : Nat, step ≤ 2 := ⟨0, by omega⟩
    contradiction
  all_goals grind

example : (loopAccum 5).run = some 0 := by native_decide

/- ============================================================================
   4. Angelic Non-Determinism (`AngelicT Option`)
   ============================================================================ -/

/-- An angelic program choosing a boolean witness. -/
method pickAngelic (n : Nat) returns (res : Nat) in AngelicT Option
  signals False
  ensures res > n
do
  let (b : Bool) :| b = true
  return n + 1

prove_correct pickAngelic by
  velvet_vcgen [pickAngelic] with try finish

example : (pickAngelic 10).run = some 11 := by native_decide

/-- An angelic program choosing a positive natural increment. -/
method pickAngelicChoice (n : Nat) returns (res : Nat) in AngelicT Option
  signals False
  ensures res > n
do
  let (diff : Nat) :| diff > 0
  return n + diff

prove_correct pickAngelicChoice by
  velvet_vcgen [pickAngelicChoice] with try finish
  case diff => exact Nat.zero_lt_one

example : (pickAngelicChoice 10).run = some 11 := by native_decide

/-- Synthesizing a non-trivial factor of 10 angelically. -/
method findDivisor (n : Nat) returns (d : Nat) in AngelicT Option
  signals False
  ensures d > 1 ∧ d < 10 ∧ 10 % d = 0
do
  let (cand : Nat) :| cand > 1 ∧ cand < 10 ∧ 10 % cand = 0
  return cand

prove_correct findDivisor by
  velvet_vcgen [findDivisor] with try finish
  case vc3 => exact 2
  case cand => decide

example : (findDivisor 10).run = some 2 := by native_decide

/-- A `while` loop executing within `AngelicT Option` with non-deterministic choice
inside the loop body. -/
method loopAngelic (n : Nat) returns (res : Nat) in AngelicT Option
  signals False
  ensures res = n
do
  let mut i : Nat := 0
  while loop_cond : i < n
    invariant inv_i : i ≤ n
    decreasing by_rem : n - i
    done_with h_done : i = n
  do
    let (step : Nat) :| step = 1
    i := i + step
  return i

prove_correct loopAngelic by
  velvet_vcgen [loopAngelic] with try finish

example : (loopAngelic 5).run = some 5 := by native_decide

/- ============================================================================
   5. Stateful Non-Determinism (`DemonicT (StateT σ Option)`)
   ============================================================================ -/

def incCounter : DemonicT (StateT Nat Option) Nat := do
  let s ← monadLift (get : StateT Nat Option Nat)
  let (step : Nat) :| step ≥ 1
  monadLift (set (s + step) : StateT Nat Option PUnit)
  return s + step

example : (incCounter.run 10) = some (11, 11) := by native_decide

method pickNegativeInt (target : Int) returns (res : Int) in DemonicT Option
  signals False
  ensures bound : res < target
do
  let (z : Int) :| z < target
  return z

prove_correct pickNegativeInt by
  velvet_vcgen [pickNegativeInt]
  case signals1 =>
    rename_i target hnone
    exact hnone ⟨target - 1, by omega⟩
  case bound => grind

example : (pickNegativeInt (-5)).run = some (-6) := by native_decide
example : (pickNegativeInt 3).run = some 0 := by native_decide

/-- Non-deterministic interval contraction:
A loop repeatedly contracts `[low, high]` by picking an arbitrary partition point `mid`
in `[low, high)` and updating `low := mid + 1`.
Stresses termination with variable non-deterministic strides.
All loop VCs verified with explicit `case` proofs using `grind`. -/
method bisectDemonic (high : Nat) returns (res : Nat) in DemonicT Option
  signals False
  ensures bounds_equal : res = high
do
  let mut low : Nat := 0
  while loop_cond : low < high
    invariant inv_bounds : low ≤ high
    decreasing by_rem : high - low
    done_with h_done : low = high
  do
    let (mid : Nat) :| low ≤ mid ∧ mid < high
    low := mid + 1
  return low

prove_correct bisectDemonic by
  velvet_vcgen [bisectDemonic]
  case signals1 =>
    rename_i high hnone
    exact hnone ⟨low, by omega⟩
  case inv_bounds => grind
  case bounds_equal => grind
  case by_rem => grind
  case inv_bounds => grind
  case inv_bounds => grind
  case h_done => grind

example : (bisectDemonic 10).run = some 10 := by native_decide

/-- Non-deterministic 2D Manhattan grid walk:
Starting from `(0, 0)`, in each step the system nondeterministically chooses
a directional step from `Fin 2 × Fin 2` such that `dx + dy = 1`.
Because `Fin 2 × Fin 2` has a `Finitary` instance, it evaluates constructively at runtime! -/
method gridWalk (n : Nat) returns (pos : Nat × Nat) in DemonicT Option
  signals False
  ensures total_dist : pos.1 + pos.2 = n
do
  let mut x : Nat := 0
  let mut y : Nat := 0
  let mut i : Nat := 0
  while loop_cond : i < n
    invariant inv_diag : x + y = i ∧ i ≤ n
    decreasing by_rem : n - i
    done_with h_done : i = n
  do
    let (step : Fin 2 × Fin 2) :| step.1.val + step.2.val = 1
    x := x + step.1.val
    y := y + step.2.val
    i := i + 1
  return (x, y)

prove_correct gridWalk by
  velvet_vcgen [gridWalk]
  case signals1 =>
    have : ∃ step : Fin 2 × Fin 2,
        step.1.val + step.2.val = 1 := ⟨(0, 1), by decide⟩
    contradiction
  case inv_diag => grind
  case total_dist => grind
  case by_rem => grind
  case inv_diag => grind
  case inv_diag => grind
  case h_done => grind

example : (gridWalk 5).run = some (0, 5) := by native_decide

public structure TokenState where
  spent : Nat
  remaining : Nat
  deriving Repr, DecidableEq

/-- Non-deterministic Token Allocator:
Given an initial budget `capacity`, a consumer nondeterministically demands a
batch `req` with `1 ≤ req ∧ req ≤ rem` in each iteration until the budget is exhausted.
Maintains the conservation invariant `spent + rem = capacity`. -/
method allocateTokens (capacity : Nat) returns (res : TokenState) in DemonicT Option
  signals False
  ensures conservation : res.spent + res.remaining = capacity
  ensures exhausted : res.remaining = 0
do
  let mut rem : Nat := capacity
  let mut spent : Nat := 0
  while loop_cond : rem > 0
    invariant inv_budget : spent + rem = capacity
    decreasing by_rem : rem
    done_with h_done : rem = 0
  do
    let (req : Nat) :| 1 ≤ req ∧ req ≤ rem
    rem := rem - req
    spent := spent + req
  return ⟨spent, rem⟩

prove_correct allocateTokens by
  velvet_vcgen [allocateTokens]
  case signals1 =>
    have : ∃ req, 1 ≤ req ∧ req ≤ rem := ⟨1, by omega⟩
    contradiction
  case inv_budget => grind
  case conservation => grind
  case exhausted => grind
  case by_rem => grind
  case inv_budget => grind
  case inv_budget => grind
  case h_done => grind

example : (allocateTokens 10).run = some ⟨10, 0⟩ := by native_decide

public structure PartitionLists where
  pivot : Nat
  left : List Nat
  right : List Nat
  deriving Repr, DecidableEq

/-- Quicksort Partition Step with Nondeterministic Pivot:
Nondeterministically picks a pivot index `idx < xs.length`, reads `pivot := xs[idx]!`,
and partitions `xs` into sublists `left` and `right`.
Stresses:
- Array/List indexing with non-deterministic index selection
- Dual list accumulators
- Universal quantifications over dynamic sublists in loop invariants
- Discharges all 23 VCs with explicit `case <name> => grind` proofs! -/
method partitionLists (xs : List Nat) returns (res : PartitionLists) in DemonicT Option
  requires h_len : xs.length > 0
  signals False
  ensures pivot_in_list : res.pivot ∈ xs
  ensures left_le : ∀ x ∈ res.left, x ≤ res.pivot
  ensures right_gt : ∀ x ∈ res.right, x > res.pivot
  ensures total_len : res.left.length + res.right.length = xs.length
do
  let (idx : Nat) :| idx < xs.length
  let pivot := xs[idx]!
  let mut left : List Nat := []
  let mut right : List Nat := []
  let mut i : Nat := 0
  while loop_cond : i < xs.length
    invariant inv_i : i ≤ xs.length
    invariant inv_left : ∀ x ∈ left, x ≤ pivot
    invariant inv_right : ∀ x ∈ right, x > pivot
    invariant inv_len : left.length + right.length = i
    decreasing by_rem : xs.length - i
    done_with h_done : i = xs.length
  do
    if xs[i]! ≤ pivot then
      left := xs[i]! :: left
    else
      right := xs[i]! :: right
    i := i + 1
  return ⟨pivot, left, right⟩

prove_correct partitionLists by
  velvet_vcgen [partitionLists]
  case signals1 =>
    rename_i xs hnone
    exact hnone ⟨0, h_len⟩
  case inv_i => grind
  case inv_left => grind
  case inv_right => grind
  case inv_len => grind
  case pivot_in_list => grind
  case left_le => grind
  case right_gt => grind
  case total_len => grind
  case by_rem => grind
  case inv_i => grind
  case inv_left => grind
  case inv_right => grind
  case inv_len => grind
  case by_rem => grind
  case inv_i => grind
  case inv_left => grind
  case inv_right => grind
  case inv_len => grind
  case inv_i => grind
  case inv_left => grind
  case inv_right => grind
  case inv_len => grind
  case h_done => grind

example : (partitionLists [5, 2, 8, 1, 9, 3]).run = some ⟨5, [3, 1, 2, 5], [9, 8]⟩ := by native_decide

/- ============================================================================
   6. Every kind of non-deterministic `while` loop

   One program per `while` spec over `NonDetT`: partial or total correctness, with or without
   `done_with`, and with or without a `return`. `NonDetLoopVCs.lean` pins their VCs.
   ============================================================================ -/

/-- Read `n` items from a source that returns one or two items per read. -/
method batchedRead (n : Nat) returns (reads : Nat) in DemonicT Option
  signals False
  ensures at_most_n : reads ≤ n
do
  let mut left := n
  let mut reads := 0
  while 0 < left
    invariant progress : reads + left ≤ n
    decreasing left
  do
    let (got : Nat) :| got = 1 ∨ got = 2
    left := left - min got left
    reads := reads + 1
  return reads

prove_correct batchedRead by
  velvet_vcgen [batchedRead] with finish

/-- Send `total` bytes over a channel that accepts one or two bytes at a time. -/
method chunkedSend (total : Nat) returns (sent : Nat) in DemonicT Option
  signals False
  ensures all_sent : sent = total
do
  let mut sent := 0
  while sent < total
    invariant sent_le : sent ≤ total
    decreasing total - sent
    done_with finished : sent = total
  do
    let (chunk : Nat) :| chunk = 1 ∨ chunk = 2
    sent := sent + min chunk (total - sent)
  return sent

prove_correct chunkedSend by
  velvet_vcgen [chunkedSend] with finish

/-- Try an operation up to `maxAttempts` times; it reports status `0` on success. Return the
attempt that succeeded. -/
method retry (maxAttempts : Nat) returns (res : Option Nat) in DemonicT Option
  signals False
  ensures within_budget : ∀ k, res = some k → k < maxAttempts
do
  let mut attempt := 0
  while attempt < maxAttempts
    invariant bound : attempt ≤ maxAttempts
    decreasing maxAttempts - attempt
  do
    let (status : Nat) :| status = 0 ∨ status = 1
    if status = 0 then return some attempt
    attempt := attempt + 1
  return none

prove_correct retry by
  velvet_vcgen [retry] with finish

/-- `retry`, returning how many attempts were made. -/
method retryCount (maxAttempts : Nat) returns (used : Nat) in DemonicT Option
  signals False
  ensures within_budget : used ≤ maxAttempts
do
  let mut attempt := 0
  while attempt < maxAttempts
    invariant bound : attempt ≤ maxAttempts
    decreasing maxAttempts - attempt
    done_with exhausted : attempt = maxAttempts
  do
    let (status : Nat) :| status = 0 ∨ status = 1
    if status = 0 then return attempt + 1
    attempt := attempt + 1
  return attempt

prove_correct retryCount by
  velvet_vcgen [retryCount] with finish

/-- Pick any number, then count it down. No `Nat` bounds the iterations before the pick, so the
measure is a lexicographic pair (verse-lab/velvet#35). -/
method pickThenCount returns (res : Nat) in DemonicT Option
  signals False
  ensures res = 0
do
  let mut started := false
  let mut k : Nat := 0
  while running : ¬(started ∧ k = 0)
    invariant trivial : True
    decreasing by_phase : (if started then 0 else 1, k)
    done_with h_done : started ∧ k = 0
  do
    if ¬started then
      let (j : Nat) :| True
      k := j
      started := true
    else
      k := k - 1
  return k

prove_correct pickThenCount by
  velvet_vcgen [pickThenCount]
  case signals1 => simp_all
  all_goals grind

set_option velvet.semantics.termination "partial" in
/-- Poll a service until it reports ready, which may never happen. -/
method pollUntilReady returns (polls : Nat) in DemonicT Option
  signals divergence_allowed : True
  ensures polled : 1 ≤ polls
do
  let mut ready := false
  let mut polls := 0
  while !ready
    invariant counted : ready = true → 1 ≤ polls
  do
    let (r : Bool) :| r = true ∨ r = false
    ready := r
    polls := polls + 1
  return polls

set_option velvet.semantics.termination "partial" in
prove_correct pollUntilReady by
  velvet_vcgen [pollUntilReady] with finish

set_option velvet.semantics.termination "partial" in
/-- Rejection sampling: draw values until one is at least `t`. -/
method sampleAtLeast (t : Nat) returns (v : Nat) in DemonicT Option
  signals divergence_allowed : True
  ensures accepted : t ≤ v
do
  let mut v := 0
  while v < t
    done_with accepted : t ≤ v
  do
    let (x : Nat) :| True
    v := x
  return v

set_option velvet.semantics.termination "partial" in
prove_correct sampleAtLeast by
  velvet_vcgen [sampleAtLeast] with finish

set_option velvet.semantics.termination "partial" in
/-- Rejection sampling written with an early `return`. -/
method sampleAtLeastReturn (t : Nat) returns (v : Nat) in DemonicT Option
  signals divergence_allowed : True
  ensures accepted : t ≤ v
do
  while true
    invariant sampling : True
  do
    let (x : Nat) :| True
    if t ≤ x then return x
  return t

set_option velvet.semantics.termination "partial" in
prove_correct sampleAtLeastReturn by
  velvet_vcgen [sampleAtLeastReturn] with finish

set_option velvet.semantics.termination "partial" in
/-- Rejection sampling into `[lo, hi]`, accepting `lo` as soon as it is drawn. -/
method sampleInRange (lo hi : Nat) returns (v : Nat) in DemonicT Option
  signals divergence_allowed : True
  ensures in_range : lo ≤ v ∧ v ≤ hi
do
  let mut v := hi + 1
  while v < lo ∨ hi < v
    done_with in_range : lo ≤ v ∧ v ≤ hi
  do
    let (x : Nat) :| True
    if x = lo ∧ lo ≤ hi then return lo
    v := x
  return v

set_option velvet.semantics.termination "partial" in
prove_correct sampleInRange by
  velvet_vcgen [sampleInRange] with finish

end Velvet.Examples.NonDet
