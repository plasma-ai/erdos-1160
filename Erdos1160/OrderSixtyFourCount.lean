module

public import Erdos1160.OrderOneHundredNinetyTwoRankBudget
public import Erdos1160.OrderSixtyFourLowRank
public import Erdos1160.TwoGroupExtremeRanks

import Erdos1160.OrderSixtyFourRankFiveCount

/-!
# Summing the order-64 rank counts
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- There are at most 1068 isomorphism classes of groups of order 64. -/
theorem g_sixty_four_le_1068 : g 64 ≤ 1068 := by
  have h := g_two_pow_le_sum_rank 6
  obtain ⟨h2, h3, h4⟩ := order_sixty_four_middle_rank_caps
  let bounds : Fin 7 → ℕ := ![0, 1, 205, 717, 137, 7, 1]
  have hD (d : Fin 7) : orderSixtyFourRankCount d.val ≤ bounds d := by
    fin_cases d
    · exact order_sixty_four_rank_zero_eq_zero.le
    · exact order_sixty_four_rank_one_le_one
    · exact h2
    · exact h3
    · exact h4
    · exact g_sixty_four_rank_five_le_seven
    · exact order_sixty_four_rank_six_le_one
  calc
    g 64 ≤ ∑ d : Fin 7, orderSixtyFourRankCount d.val := h
    _ ≤ ∑ d : Fin 7, bounds d := sum_le_sum fun d _ => hD d
    _ = 1068 := by decide +kernel

/-- info: 'Erdos1160.g_sixty_four_le_1068' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_sixty_four_le_1068

end Erdos1160
