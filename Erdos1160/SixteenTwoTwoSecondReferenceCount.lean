module

public import Erdos1160.SixteenTwoTwoSecondReferenceAutomorphisms
public import Erdos1160.SixteenTwoTwoShearOuterProfileBridge

/-!
# The shear reference contribution

The two binary lines give at most 618 outer images. Each image gives
one chart with six fibres in the center of order thirty-two.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The full bound for the second marked reference at order 1024. -/
theorem sixteenTwoTwo_second_reference_classes_le :
    gWith (SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 1)) 1024 ≤ 618 * 32 ^ 6 := by
  obtain ⟨F, hF⟩ := exists_sixteenTwoTwo_shear_outer_profile_ranges sixteenTwoTwoSecondOuterLabel
    sixteenTwoTwoSecondOuterLabel_injective sixteenTwoTwoSecondOuterLabel_one
    sixteenTwoTwoSecondOuterLabel_mul
  exact sixteenTwoTwo_second_reference_classes_le_of_outer_image_cover F hF

end Erdos1160

/--
info: 'Erdos1160.sixteenTwoTwo_second_reference_classes_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sixteenTwoTwo_second_reference_classes_le
