module

public import Erdos1160.HigmanDisjointCount
import all Erdos1160.OrderFiveHundredTwelveDisjointLower

@[expose] public section

open Finset

namespace Erdos1160.Higman

open Classical in
/-- The four retained quadratic families have distinct quotient dimensions. -/
theorem g_order16384_disjoint_gap_gt :
    8684667270165794669373359594365989528 < g (2 ^ 14) - g (2 ^ 13) := by
  let ranks : Finset ℕ := {7, 8, 9, 10}
  let T (d : ℕ) := retainedHigmanClasses d (14 - d)
  have hdisj : (ranks : Set ℕ).PairwiseDisjoint T :=
    fun _ _ _ _ hne => retained_higman_classes_disjoint hne
  have hsum : (∑ d ∈ ranks, #(T d)) ≤ (outsideDoubleClasses 14).ncard := by
    refine sum_card_le_of_disjoint_cover (outsideDoubleClasses_finite 14) hdisj ?_
    intro d hd
    have hle : d ≤ 14 := by
      simp only [ranks, mem_insert, mem_singleton] at hd
      omega
    exact retained_higman_classes_in_gap (d := d) (k := 14 - d) (m := 14) (Nat.add_sub_of_le hle)
  unfold ranks at hsum
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    ncard_outsideDoubleClasses 14 (by decide)] at hsum
  rw [show 14 - 1 = 13 by decide] at hsum
  have h7 : 3740986067083928875931120193878 + 1 ≤ #(T 7) :=
    retained_higman_classes_lower 7 7 3740986067083928875931120193878 (by decide) (by decide +kernel)
  have h8 : 976831720464965556155830445390162128 + 1 ≤ #(T 8) :=
    retained_higman_classes_lower 8 6 976831720464965556155830445390162128 (by decide) (by decide +kernel)
  have h9 : 7707603719116275294290300844732456437 + 1 ≤ #(T 9) :=
    retained_higman_classes_lower 9 5 7707603719116275294290300844732456437 (by decide) (by decide +kernel)
  have h10 : 228089598486734998352373123177082 + 1 ≤ #(T 10) :=
    retained_higman_classes_lower 10 4 228089598486734998352373123177082 (by decide) (by decide +kernel)
  omega

end Erdos1160.Higman
