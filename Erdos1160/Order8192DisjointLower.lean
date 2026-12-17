module

public import Erdos1160.HigmanDisjointCount
import all Erdos1160.OrderFiveHundredTwelveDisjointLower

@[expose] public section

open Finset

namespace Erdos1160.Higman

open Classical in
/-- The three retained quadratic families have distinct quotient dimensions. -/
theorem g_order8192_disjoint_gap_gt :
    28878910465856192383146065018 < g (2 ^ 13) - g (2 ^ 12) := by
  let ranks : Finset ℕ := {7, 8, 9}
  let T (d : ℕ) := retainedHigmanClasses d (13 - d)
  have hdisj : (ranks : Set ℕ).PairwiseDisjoint T :=
    fun _ _ _ _ hne => retained_higman_classes_disjoint hne
  have hsum : (∑ d ∈ ranks, #(T d)) ≤ (outsideDoubleClasses 13).ncard := by
    refine sum_card_le_of_disjoint_cover (outsideDoubleClasses_finite 13) hdisj ?_
    intro d hd
    have hle : d ≤ 13 := by
      simp only [ranks, mem_insert, mem_singleton] at hd
      omega
    exact retained_higman_classes_in_gap (d := d) (k := 13 - d) (m := 13) (Nat.add_sub_of_le hle)
  unfold ranks at hsum
  rw [sum_insert (by decide), sum_insert (by decide), sum_singleton,
    ncard_outsideDoubleClasses 13 (by decide)] at hsum
  rw [show 13 - 1 = 12 by decide] at hsum
  have h7 : 113273940987584061257498852 + 1 ≤ #(T 7) :=
    retained_higman_classes_lower 7 6 113273940987584061257498852 (by decide) (by decide +kernel)
  have h8 : 28656981142113471079143183395 + 1 ≤ #(T 8) :=
    retained_higman_classes_lower 8 5 28656981142113471079143183395 (by decide) (by decide +kernel)
  have h9 : 108655382755137242745382769 + 1 ≤ #(T 9) :=
    retained_higman_classes_lower 9 4 108655382755137242745382769 (by decide) (by decide +kernel)
  omega

end Erdos1160.Higman
