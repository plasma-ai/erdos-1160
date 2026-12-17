module

public import Erdos1160.BinaryThreeOuterImageCount
public import Erdos1160.Order1024RankFourSixteenTwoTwoReferenceBounds

import all Erdos1160.SixteenTwoTwoMarkedReferences
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The outer image count for the transvection reference

The center of the transvection reference lies in the parity mark, so the
central relation fibres already have the required size.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev ThirdReference := SixteenTwoTwoReferenceGroup 2

private def thirdReferenceElement (u : ZMod 32) (v w : ZMod 2) : ThirdReference :=
  ⟨Multiplicative.ofAdd (u, v), Multiplicative.ofAdd w⟩

private theorem thirdReference_even_of_commutes_with_complement :
    ∀ (u : ZMod 32) (v w : ZMod 2),
      thirdReferenceElement 0 0 1 * thirdReferenceElement u v w =
        thirdReferenceElement u v w * thirdReferenceElement 0 0 1 → parity u = 0 := by
  decide +kernel

/-- For the transvection reference, the full center has the size of the central mark. -/
theorem card_center_sixteenTwoTwoThirdReference :
    Nat.card (Subgroup.center (SixteenTwoTwoReferenceGroup 2)) = 32 := by
  have hle : Subgroup.center ThirdReference ≤
      (sixteenTwoTwoMarkedReference 2).extension.inl.range := by
    intro z hz
    rw [(sixteenTwoTwoMarkedReference 2).extension.range_inl_eq_ker_rightHom]
    apply MonoidHom.mem_ker.mpr
    change rightHom 2 z = 1
    apply Multiplicative.toAdd.injective
    funext j
    change parity z.left.toAdd.1 = 0
    exact thirdReference_even_of_commutes_with_complement
      z.left.toAdd.1 z.left.toAdd.2 z.right.toAdd
        (Subgroup.mem_center_iff.mp hz (thirdReferenceElement 0 0 1))
  have h := card_sixteenTwoTwoReference_center_inf_mark 2
  rw [inf_eq_left.mpr hle] at h
  exact h

/-- Thirty-eight outer image profiles suffice for the transvection reference bound. -/
theorem sixteenTwoTwo_third_reference_classes_le_of_outer_image_cover
    (F : Fin 38 → Subgroup
      (MulAut (SixteenTwoTwoReferenceGroup 2) ⧸
        (MulAut.conj : SixteenTwoTwoReferenceGroup 2 →* MulAut (SixteenTwoTwoReferenceGroup 2)).range))
    (hF : ∀ φ : Multiplicative (Fin 3 → ZMod 2) →*
      (MulAut (SixteenTwoTwoReferenceGroup 2) ⧸
        (MulAut.conj : SixteenTwoTwoReferenceGroup 2 →* MulAut (SixteenTwoTwoReferenceGroup 2)).range),
      ∃ i, φ.range = F i) :
    gWith (SixteenTwoTwoMarkedKernelClass (sixteenTwoTwoMarkedReference 2)) 1024 ≤ 38 * 32 ^ 6 := by
  have h := binary_three_extension_classes_le_of_outer_image_cover 1024 F hF
  rw [card_center_sixteenTwoTwoThirdReference] at h
  exact (Higman.gWith_le_of_order_cover (by rintro P _ ⟨S, _, _⟩; exact ⟨S⟩)).trans h

end Erdos1160
