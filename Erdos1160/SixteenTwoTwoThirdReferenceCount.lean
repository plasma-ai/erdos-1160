module

public import Erdos1160.SixteenTwoTwoThirdReferenceAutomorphisms
public import Erdos1160.SixteenTwoTwoTransvectionOuterProfileBridge

import Mathlib.Tactic.FinCases

/-!
# The transvection reference contribution

There are thirty-eight possible elementary outer images. Each image gives
one chart with six fibres in the center of order thirty-two.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The full bound for the third marked reference at order 1024. -/
theorem sixteenTwoTwo_third_reference_classes_le :
    gWith (SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 2)) 1024 ≤ 38 * 32 ^ 6 := by
  obtain ⟨F, hF⟩ := exists_sixteenTwoTwo_outer_profile_ranges sixteenTwoTwoThirdOuterLabel
    sixteenTwoTwoThirdOuterLabel_injective sixteenTwoTwoThirdOuterLabel_one
    sixteenTwoTwoThirdOuterLabel_mul
  exact sixteenTwoTwo_third_reference_classes_le_of_outer_image_cover F hF

/-- The checked third reference leaves the first two marked counts as inputs. -/
theorem rank_four_sixteenTwoTwo_classes_le_of_first_two_reference_counts
    (h₀ : gWith (SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 0)) 1024 ≤ 866 * 64 ^ 6)
    (h₁ : gWith (SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 1)) 1024 ≤ 618 * 32 ^ 6) :
    gWith RankFourSixteenTwoTwoNoncentralFrattini 1024 ≤ 60215441489920 := by
  apply rank_four_sixteenTwoTwo_classes_le_of_explicit_reference_counts
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact sixteenTwoTwo_third_reference_classes_le

end Erdos1160

/--
info: 'Erdos1160.rank_four_sixteenTwoTwo_classes_le_of_first_two_reference_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_four_sixteenTwoTwo_classes_le_of_first_two_reference_counts
