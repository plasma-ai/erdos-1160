module

public import Erdos1160.OrderOneHundredTwentyEightVerifiedCertificates
public import Erdos1160.OrderOneHundredTwentyEightRankFiveCount
import Erdos1160.OrderSixtyFourCount
import all Erdos1160.OrderThreeHundredEightyFourBudget

/-!
# A group count at order 128

The existing generator rank counts give a bound on the total.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

/-- There are at most 163888 isomorphism classes of groups of order 128. -/
theorem g_one_hundred_twenty_eight_le : g 128 ≤ 163888 := by
  let caps : Fin 8 → ℕ := ![0, 1, 2816, 46864, 68096, 45854, 256, 1]
  obtain ⟨h₂, h₃, h₄⟩ := g_one_hundred_twenty_eight_middle_rank_caps
  have hcaps (d : Fin 8) : orderOneHundredTwentyEightRankCount d ≤ caps d := by
    fin_cases d
    · exact order_one_hundred_twenty_eight_rank_zero_eq_zero.le
    · exact order_one_hundred_twenty_eight_rank_one_le_one
    · exact h₂
    · exact h₃
    · exact h₄
    · exact g_one_hundred_twenty_eight_rank_five_le
    · exact g_one_hundred_twenty_eight_rank_six_le
    · exact g_one_hundred_twenty_eight_rank_seven_le_one
  calc
    g 128 ≤ ∑ d : Fin 8, orderOneHundredTwentyEightRankCount d := g_two_pow_le_sum_rank 7
    _ ≤ ∑ d : Fin 8, caps d := sum_le_sum fun d _ => hcaps d
    _ = 163888 := by decide

/-- info: 'Erdos1160.g_one_hundred_twenty_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_twenty_eight_le

end Erdos1160
