module

public import Velvet
public meta import Velvet

open Std.WP

@[grind]
public def cnt (arr : Array Int) (x : Int) : Nat := arr.toList.count x

@[grind]
public def sameElems (a b : Array Int) : Prop := ∀ x, cnt a x = cnt b x

@[grind]
public def SortedUpTo (arr : Array Int) (n : Nat) : Prop :=
  ∀ i j, i ≤ j → j < n → arr[i]! ≤ arr[j]!


set_option maxHeartbeats 10000000 in
set_option velvet.semantics.termination "total" in
method insertionSort (arr : Array Int)
  returns (res : Array Int)
  requires size_pos: arr.size > 0
  ensures sorted: SortedUpTo res res.size
  ensures elems_same: sameElems res arr
do
  let mut res := arr
  let mut n : Nat := 1
  while loop_cond: n ≠ res.size
    invariant sz_inv: res.size = arr.size
    invariant n_le: n ≤ res.size
    invariant sorted_prefix: SortedUpTo res n
    invariant elems_inv: sameElems res arr
    decreasing by_size: res.size - n
  do
    let mut mind := n
    while inner_cond: mind ≠ 0
      invariant inner_sz: res.size = arr.size
      invariant mind_le: mind ≤ n
      invariant inner_sorted: ∀ i j, i ≤ j → j < n + 1 → j ≠ mind → res[i]! ≤ res[j]!
      invariant inner_elems: sameElems res arr
      decreasing by_mind: mind
    do
      if res[mind]! < res[mind - 1]! then
        let tmp := res[mind]!
        res := res.set! mind res[mind - 1]!
        res := res.set! (mind - 1) tmp
      else
        res := res
      mind := mind - 1
    n := n + 1
  return res

prove_correct insertionSort by
  velvet_vcgen [insertionSort] with try finish
  all_goals
    intro i j hij hj hjm
    have := inner_sorted i j
    have := inner_sorted i (mind - 1)
    have := inner_sorted (mind - 1) j
    grind
