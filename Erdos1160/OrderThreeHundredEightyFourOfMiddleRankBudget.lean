module

public import Erdos1160.OrderOneHundredTwentyEightRankFiveCount
public import Erdos1160.OrderThreeHundredEightyFourBudget
public import Erdos1160.OrderThreeHundredEightyFourDihedral
public import Erdos1160.OrderThreeHundredEightyFourSymmetricFour

/-!
# The remaining order-384 count

The checked mixed Sylow counts and the other normal Sylow ranks leave one
weighted count of order-128 groups at generator ranks two through four.
-/

@[expose] public section

namespace Erdos1160

/-- The remaining weighted order-128 count suffices for the order-384 bound. -/
theorem g_three_hundred_eighty_four_le_of_middle_rank_budget
    (h : 5 * orderOneHundredTwentyEightRankCount 2 +
      9 * orderOneHundredTwentyEightRankCount 3 +
      20 * orderOneHundredTwentyEightRankCount 4 ≤ 2226125) :
    g 384 ≤ 5716431 := by
  refine g_three_hundred_eighty_four_le_of_counts le_rfl le_rfl le_rfl
    g_one_hundred_twenty_eight_rank_five_le gWith_symmetric_four_kernel_sixteen_le
    gWith_order_three_hundred_eighty_four_dihedral_le ?_
  have hnumeric : 2226125 + 36 * 45854 + 333504 + 1479264 ≤ 5689637 := by decide +kernel
  exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h _) _) _).trans hnumeric

/-- The separate rank caps are within the remaining weighted count. -/
theorem g_three_hundred_eighty_four_le_of_middle_rank_caps
    (h₂ : orderOneHundredTwentyEightRankCount 2 ≤ 2816)
    (h₃ : orderOneHundredTwentyEightRankCount 3 ≤ 46864)
    (h₄ : orderOneHundredTwentyEightRankCount 4 ≤ 68096) :
    g 384 ≤ 5716431 := by
  apply g_three_hundred_eighty_four_le_of_middle_rank_budget
  calc
    _ ≤ 5 * 2816 + 9 * 46864 + 20 * 68096 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₂) (Nat.mul_le_mul_left _ h₃))
        (Nat.mul_le_mul_left _ h₄)
    _ ≤ _ := by decide +kernel

/-- info: 'Erdos1160.g_three_hundred_eighty_four_le_of_middle_rank_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_eighty_four_le_of_middle_rank_caps

end Erdos1160
