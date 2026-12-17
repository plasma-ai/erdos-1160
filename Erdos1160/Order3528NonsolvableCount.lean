module

public import Erdos1160.Order3528RadicalQuotients
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import all Erdos1160.Order2352And3000Count
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderFiveHundredFourNormalizerCosetBound

/-!
# Nonsolvable groups of order 3528
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order3528_lift_values :
    refinedRadicalChiefLiftMultiplier 168 5 3528 = 112896 ∧
    refinedRadicalChiefLiftMultiplier 504 3 3528 = 3528 := by decide +kernel

/-- The two radical quotients contribute at most 3,241,103,040 nonsolvable classes. -/
theorem gWith_order3528_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 3528 ≤ 3241103040 := by
  have h₁ := gWith_radical_quotient_le_of_refined_terminal_cap 168 5 3528 1400 112896 (by decide)
    g_one_hundred_sixty_eight_le_1400 (by decide) order3528_lift_values.1
  have h₂ := gWith_radical_quotient_le_of_refined_terminal_cap 504 3 3528 873880 3528 (by decide)
    g_five_hundred_four_le_873880 (by decide) order3528_lift_values.2
  exact (nonsolvable_count_le_two_terminals order3528_radical_quotient_cover).trans (Nat.add_le_add h₁ h₂)

end Erdos1160
