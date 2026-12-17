module

public import Erdos1160.HigmanDisjointCount

import all Erdos1160.OrderFiveHundredTwelveDisjointLower

/-!
# Disjoint Higman families of order 4096
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

open Classical in
/-- The retained rank-seven and rank-eight Higman classes give a lower
bound on the gap between the group counts at orders 4096 and 2048. -/
theorem g_four_thousand_ninety_six_disjoint_gap_gt :
    1057547290281666243341 < g (2 ^ 12) - g (2 ^ 11) := by
  let ranks : Finset ℕ := {7, 8}
  let T (d : ℕ) := retainedHigmanClasses d (12 - d)
  have hdisj : (ranks : Set ℕ).PairwiseDisjoint T :=
    fun _ _ _ _ hne => retained_higman_classes_disjoint hne
  have hsum : (∑ d ∈ ranks, #(T d)) ≤ (outsideDoubleClasses 12).ncard := by
    refine sum_card_le_of_disjoint_cover (outsideDoubleClasses_finite 12) hdisj ?_
    intro d hd
    have hd12 : d ≤ 12 := by
      simp only [ranks, mem_insert, mem_singleton] at hd
      omega
    exact retained_higman_classes_in_gap (d := d) (k := 12 - d) (m := 12) (Nat.add_sub_of_le hd12)
  unfold ranks at hsum
  rw [sum_insert (by decide), sum_singleton, ncard_outsideDoubleClasses 12 (by decide)] at hsum
  change #(T 7) + #(T 8) ≤ g (2 ^ 12) - g (2 ^ 11) at hsum
  have hseven : 850708378166592071801 + 1 ≤ #(T 7) :=
    retained_higman_classes_lower 7 5 850708378166592071801 (by decide) (by decide +kernel)
  have height : 206838912115074171540 + 1 ≤ #(T 8) :=
    retained_higman_classes_lower 8 4 206838912115074171540 (by decide) (by decide +kernel)
  omega

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.g_four_thousand_ninety_six_disjoint_gap_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.g_four_thousand_ninety_six_disjoint_gap_gt
