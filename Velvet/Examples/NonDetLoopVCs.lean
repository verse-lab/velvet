module

public import Velvet.Examples.NonDet
public meta import Velvet.Examples.NonDet

/-!
# Non-deterministic loops: verification conditions

The verification conditions `velvet_vcgen` produces for the loops in section 6 of `NonDet.lean`,
one for each `while` spec over `NonDetT`, in order, each with its goal pinned by `show`. If
`velvet_vcgen` changes how many VCs a loop produces, what they are called, or what they ask for,
these fail.
-/

namespace Velvet.Examples.NonDet

example : batchedRead.spec_triple := by
  unfold batchedRead.spec_triple
  intro n
  velvet_vcgen [batchedRead]
  case progress =>
    show
      0 + n ≤ n
    grind
  case signals1 =>
    show
      False
    grind
  case termination =>
    rename_i left₀ _ _
    show
      left < left₀
    grind
  case progress =>
    show
      reads + left ≤ n
    grind
  case at_most_n =>
    show
      reads ≤ n
    grind

example : chunkedSend.spec_triple := by
  unfold chunkedSend.spec_triple
  intro total
  velvet_vcgen [chunkedSend]
  case sent_le =>
    show
      0 ≤ total
    grind
  case all_sent =>
    show
      sent = total
    grind
  case signals1 =>
    show
      False
    grind
  case termination =>
    rename_i sent₀ _
    show
      total - sent < total - sent₀
    grind
  case sent_le =>
    show
      sent ≤ total
    grind
  case sent_le =>
    show
      sent ≤ total
    grind
  case finished =>
    show
      sent = total
    grind

example : retry.spec_triple := by
  unfold retry.spec_triple
  intro maxAttempts
  velvet_vcgen [retry]
  case bound =>
    show
      0 ≤ maxAttempts
    grind
  case signals1 =>
    show
      False
    grind
  case within_budget =>
    show
      ∀ (k : Nat), some attempt = some k → k < maxAttempts
    grind
  case termination =>
    rename_i attempt₀ _
    show
      maxAttempts - attempt < maxAttempts - attempt₀
    grind
  case bound =>
    show
      attempt ≤ maxAttempts
    grind
  case within_budget =>
    show
      ∀ (k : Nat), none = some k → k < maxAttempts
    grind

example : retryCount.spec_triple := by
  unfold retryCount.spec_triple
  intro maxAttempts
  velvet_vcgen [retryCount]
  case bound =>
    show
      0 ≤ maxAttempts
    grind
  case signals1 =>
    show
      False
    grind
  case within_budget =>
    show
      attempt + 1 ≤ maxAttempts
    grind
  case termination =>
    rename_i attempt₀ _
    show
      maxAttempts - attempt < maxAttempts - attempt₀
    grind
  case bound =>
    show
      attempt ≤ maxAttempts
    grind
  case bound =>
    show
      attempt ≤ maxAttempts
    grind
  case exhausted =>
    show
      attempt = maxAttempts
    grind
  case within_budget =>
    show
      attempt ≤ maxAttempts
    grind

example : pickThenCount.spec_triple := by
  unfold pickThenCount.spec_triple
  velvet_vcgen [pickThenCount]
  case ensures1 =>
    show
      k = 0
    grind
  case signals1 =>
    show
      False
    simp_all
  case by_phase =>
    rename_i k₀ _
    show
      (0 < if started = true then 0 else 1) ∨ (0 = if started = true then 0 else 1) ∧ k < k₀
    grind
  case by_phase =>
    rename_i k₀
    show
      ((if started = true then 0 else 1) < if started = true then 0 else 1) ∨ k < k₀
    grind
  case h_done =>
    show
      started = true ∧ k = 0
    grind

set_option velvet.semantics.termination "partial" in
example : pollUntilReady.spec_triple := by
  unfold pollUntilReady.spec_triple
  velvet_vcgen [pollUntilReady]
  case counted =>
    show
      ready = true → 1 ≤ polls
    grind
  case polled =>
    show
      1 ≤ polls
    grind

set_option velvet.semantics.termination "partial" in
example : sampleAtLeast.spec_triple := by
  unfold sampleAtLeast.spec_triple
  intro t
  velvet_vcgen [sampleAtLeast]
  case accepted =>
    show
      t ≤ v
    grind
  case accepted =>
    show
      t ≤ x
    grind

set_option velvet.semantics.termination "partial" in
example : sampleAtLeastReturn.spec_triple := by
  unfold sampleAtLeastReturn.spec_triple
  intro t
  velvet_vcgen [sampleAtLeastReturn]
  case accepted =>
    rename_i i
    show
      t ≤ i.val
    grind

set_option velvet.semantics.termination "partial" in
example : sampleInRange.spec_triple := by
  unfold sampleInRange.spec_triple
  velvet_vcgen [sampleInRange]
  case in_range =>
    rename_i lo hi _
    show
      lo ≤ lo ∧ lo ≤ hi
    grind
  case in_range =>
    rename_i lo hi
    show
      lo ≤ x ∧ x ≤ hi
    grind
  case in_range =>
    rename_i lo hi _
    show
      lo ≤ v ∧ v ≤ hi
    grind

end Velvet.Examples.NonDet
