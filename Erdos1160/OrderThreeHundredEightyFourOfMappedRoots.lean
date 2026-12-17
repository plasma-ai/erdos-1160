module

public import Erdos1160.OrderOneHundredTwentyEightCoarseRankTwo
public import Erdos1160.OrderOneHundredTwentyEightIndependentRankCaps
public import Erdos1160.OrderThreeHundredEightyFourOfMiddleRankBudget

import Erdos1160.OrderSixtyFourRootIsomCoverage

/-!
# The order-384 bound from mapped quotient roots

The relation-layer count handles rank two. Only ranks three and four
use the representative extensions and root isomorphism checks.
-/

@[expose] public section

namespace Erdos1160

/-- The mapped root and representative checks at ranks three and four suffice at order 384. -/
theorem g_three_hundred_eighty_four_le_of_mapped_root_checks
    (hmap3 : Order128RootMapsChecked order128RankThreeRepresentative
      order64RankThreeRootIsomData order64RankThreeRootInverseData)
    (hcap3 : ∀ j, (order128RankThreeRepresentative j).Checked)
    (hmap4 : Order128RootMapsChecked order128RankFourRepresentative
      order64RankFourRootIsomData order64RankFourRootInverseData)
    (hcap4 : ∀ j, (order128RankFourRepresentative j).Checked) :
    g 384 ≤ 5716431 := by
  obtain ⟨h₃, h₄⟩ := g_one_hundred_twenty_eight_rank_three_four_caps_of_mapped_certificates
    order64_rank_three_root_isom_source_cover hmap3 hcap3
    order64_rank_four_root_isom_source_cover hmap4 hcap4
  apply g_three_hundred_eighty_four_le_of_middle_rank_budget
  calc
    _ ≤ 5 * 25088 + 9 * 7968 + 20 * 35584 :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ order128_rank_two_classes_le)
        (Nat.mul_le_mul_left _ h₃)) (Nat.mul_le_mul_left _ h₄)
    _ ≤ _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.g_three_hundred_eighty_four_le_of_mapped_root_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_hundred_eighty_four_le_of_mapped_root_checks
