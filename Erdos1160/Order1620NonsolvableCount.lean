module

public import Erdos1160.Order1620RadicalQuotientCount
public import Erdos1160.SolvableRadicalChiefFactorFiniteCount

import Erdos1160.OrderFiveHundredForty
import Erdos1160.OrderOneHundredEighty
import Erdos1160.OrderSixty

/-!
# An upper bound for nonsolvable classes at order 1620
-/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order1620_radical_lift_multipliers :
    refinedRadicalChiefLiftMultiplier 60 5 1620 = 6930036 ∧
      refinedRadicalChiefLiftMultiplier 180 5 1620 = 446148 ∧
      refinedRadicalChiefLiftMultiplier 540 5 1620 = 2916 := by
  decide +kernel

/-- There are at most 168634534392 nonsolvable classes of order 1620. -/
theorem gWith_order1620_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 1620 ≤ 168634534392 := by
  have h₁ := gWith_radical_quotient_le_of_refined_terminal_cap 60 5 1620 29 6930036
    (by decide) g_sixty_le_twenty_nine (by decide) order1620_radical_lift_multipliers.1
  have h₂ := gWith_radical_quotient_le_of_refined_terminal_cap 180 5 1620 201 446148
    (by decide) g_one_hundred_eighty_le (by decide) order1620_radical_lift_multipliers.2.1
  have h₃ := gWith_radical_quotient_le_of_refined_terminal_cap 540 5 1620 57731100 2916
    (by decide) g_five_hundred_forty_le (by decide) order1620_radical_lift_multipliers.2.2
  exact gWith_order1620_nonsolvable_le_radical_quotient_counts.trans
    ((Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃).trans_eq (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.gWith_order1620_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1620_nonsolvable_le
