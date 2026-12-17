module

public import Erdos1160.OrderOneHundredTwentyEightVerifiedCertificates
public import Erdos1160.OrderThreeHundredEightyFourOfMiddleRankBudget

/-!
# The group count at order 384
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 5716431 isomorphism classes of groups of order 384. -/
theorem g_three_hundred_eighty_four_le : g 384 ≤ 5716431 := by
  obtain ⟨h₂, h₃, h₄⟩ := g_one_hundred_twenty_eight_middle_rank_caps
  exact g_three_hundred_eighty_four_le_of_middle_rank_caps h₂ h₃ h₄

/-- info: 'Erdos1160.g_three_hundred_eighty_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_eighty_four_le

end Erdos1160
