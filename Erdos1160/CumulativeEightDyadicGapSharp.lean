module

public import Erdos1160.CumulativeEightRefinedBudget
public import Erdos1160.OrderOneHundredFortyFourSharp
public import Erdos1160.OrderOneHundredNinetyTwoMarkedSharp
public import Erdos1160.OrderSixtyFourRankTwoDeduplicated
public import Erdos1160.OrderOneHundredNinetySixSharp
public import Erdos1160.OrderOneHundredSixtyEight
public import Erdos1160.OrderOneHundredSixtySharp
public import Erdos1160.OrderTwoHundredFortyRestricted
public import Erdos1160.OrderTwoHundredFortyThreeInversion
public import Erdos1160.OrderTwoHundredSharp
public import Erdos1160.OrderTwoHundredSixteenCompatible
public import Erdos1160.OrderTwoHundredTwentyFourMarked

/-!
# A sufficient dyadic gap for strict comparison at exponent eight
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The verified complementary group counts fit in any dyadic gap of at least 27,987. -/
theorem cumulative_eight_of_gap_ge_27987 (hgap : 27987 ≤ g 256 - g 128) :
    ∑ n ∈ Ico 1 (2 ^ 8), g n < g (2 ^ 8) := by
  apply cumulative_eight_of_refined_gap_budget
  unfold cumulativeEightResidualOrders
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  have h64 := g_sixty_four_le_267
  have h144 := g_one_hundred_forty_four_le_3112
  have h160 := g_one_hundred_sixty_le_1894
  have h168 := g_one_hundred_sixty_eight_le_1400
  have h192 := g_one_hundred_ninety_two_le_4361
  have h196 := g_one_hundred_ninety_six_le_712
  have h200 := g_two_hundred_le_768
  have h216 := g_two_hundred_sixteen_le_2212
  have h224 := g_two_hundred_twenty_four_le_297
  have h240 := g_two_hundred_forty_le_713
  have h243 := g_order243_le_2310
  omega

end Erdos1160

/--
info: 'Erdos1160.cumulative_eight_of_gap_ge_27987' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eight_of_gap_ge_27987
