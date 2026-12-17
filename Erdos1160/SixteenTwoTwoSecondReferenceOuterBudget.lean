module

public import Erdos1160.BinaryThreeOuterImageCount
public import Erdos1160.Order1024RankFourSixteenTwoTwoReferenceBounds

import all Erdos1160.SixteenTwoTwoMarkedReferences
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The outer image count for the shear reference

The center of the shear reference lies in the parity mark, so the
central relation fibres already have the required size.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev SecondReference := SixteenTwoTwoReferenceGroup 1

private def secondReferenceElement (u : ZMod 32) (v w : ZMod 2) : SecondReference :=
  ⟨Multiplicative.ofAdd (u, v), Multiplicative.ofAdd w⟩

private theorem secondReference_even_of_commutes_with_complement :
    ∀ (u : ZMod 32) (v w : ZMod 2),
      secondReferenceElement 0 0 1 * secondReferenceElement u v w =
        secondReferenceElement u v w * secondReferenceElement 0 0 1 → parity u = 0 := by
  decide +kernel

/-- For the shear reference, the full center has the size of the central mark. -/
theorem card_center_sixteenTwoTwoSecondReference :
    Nat.card (Subgroup.center (SixteenTwoTwoReferenceGroup 1)) = 32 := by
  have hle : Subgroup.center SecondReference ≤
      (sixteenTwoTwoMarkedReference 1).extension.inl.range := by
    intro z hz
    rw [(sixteenTwoTwoMarkedReference 1).extension.range_inl_eq_ker_rightHom]
    apply MonoidHom.mem_ker.mpr
    change rightHom 1 z = 1
    apply Multiplicative.toAdd.injective
    funext j
    change parity z.left.toAdd.1 = 0
    exact secondReference_even_of_commutes_with_complement
      z.left.toAdd.1 z.left.toAdd.2 z.right.toAdd
        (Subgroup.mem_center_iff.mp hz (secondReferenceElement 0 0 1))
  have h := card_sixteenTwoTwoReference_center_inf_mark 1
  rw [inf_eq_left.mpr hle] at h
  exact h

/-- Six hundred eighteen outer image profiles suffice for the shear reference bound. -/
theorem sixteenTwoTwo_second_reference_classes_le_of_outer_image_cover
    (F : Fin 618 → Subgroup
      (MulAut (SixteenTwoTwoReferenceGroup 1) ⧸
        (MulAut.conj : SixteenTwoTwoReferenceGroup 1 →* MulAut (SixteenTwoTwoReferenceGroup 1)).range))
    (hF : ∀ φ : Multiplicative (Fin 3 → ZMod 2) →*
      (MulAut (SixteenTwoTwoReferenceGroup 1) ⧸
        (MulAut.conj : SixteenTwoTwoReferenceGroup 1 →* MulAut (SixteenTwoTwoReferenceGroup 1)).range),
      ∃ i, φ.range = F i) :
    gWith (SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 1)) 1024 ≤ 618 * 32 ^ 6 := by
  have h := binary_three_extension_classes_le_of_outer_image_cover 1024 F hF
  rw [card_center_sixteenTwoTwoSecondReference] at h
  exact (Higman.gWith_le_of_order_cover (by rintro P _ ⟨S, _, _⟩; exact ⟨S⟩)).trans h

end Erdos1160
