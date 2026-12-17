module

public import Erdos1160.SixteenTwoTwoMarkedReferences
public import Erdos1160.Order1024RankFourSixteenTwoTwoReferenceBounds

import all Erdos1160.SixteenTwoTwoMarkedReferences
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Abelian coordinates for the first marked reference

The first action is trivial. Its reference is the direct product of a
cyclic group of order thirty-two and two cyclic groups of order two.
The marked subgroup consists of the even first coordinates.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- Binary coordinates of the two short cyclic factors. -/
abbrev SixteenTwoTwoFirstLow := ZMod 2 × ZMod 2

/-- The direct product model for the abelian marked reference. -/
abbrev SixteenTwoTwoFirstModel := Multiplicative (ZMod 32 × SixteenTwoTwoFirstLow)

/-- The trivial semidirect product in the first reference is the direct product. -/
@[no_expose] def sixteenTwoTwoFirstEquiv :
    SixteenTwoTwoReferenceGroup 0 ≃* SixteenTwoTwoFirstModel where
  toFun a := Multiplicative.ofAdd (a.left.toAdd.1, a.left.toAdd.2, a.right.toAdd)
  invFun a := ⟨Multiplicative.ofAdd (a.toAdd.1, a.toAdd.2.1), Multiplicative.ofAdd a.toAdd.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    rw [show (a * b).left = a.left * b.left from by
      rw [SemidirectProduct.mul_left, sixteenTwoTwoReferenceComplementAction_zero]]
    rfl

/-- Parity of the first coordinate of the direct product. -/
def sixteenTwoTwoFirstParity : ZMod 32 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 32) (ZMod 2)

/-- The mark transported to the abelian direct product. -/
@[no_expose] def sixteenTwoTwoFirstMark : Subgroup SixteenTwoTwoFirstModel :=
  (sixteenTwoTwoMarkedReference 0).extension.inl.range.map sixteenTwoTwoFirstEquiv.toMonoidHom

/-- A point of the direct product belongs to the mark exactly when it has even height. -/
theorem mem_sixteenTwoTwoFirstMark_iff (a : SixteenTwoTwoFirstModel) :
    a ∈ sixteenTwoTwoFirstMark ↔ sixteenTwoTwoFirstParity a.toAdd.1 = 0 := by
  rw [sixteenTwoTwoFirstMark, Subgroup.mem_map_equiv,
    (sixteenTwoTwoMarkedReference 0).extension.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  constructor
  · intro h
    exact congrArg (fun q : SixteenTwoTwoBinaryOne => q.toAdd 0) h
  · intro h
    apply Multiplicative.toAdd.injective
    funext j
    exact h

/-- There are sixty-four coefficients in the abelian reference mark. -/
theorem card_sixteenTwoTwoFirstMark : Nat.card sixteenTwoTwoFirstMark = 64 := by
  have he : (sixteenTwoTwoMarkedReference 0).extension.inl.range ≃* sixteenTwoTwoFirstMark :=
    sixteenTwoTwoFirstEquiv.subgroupMap (sixteenTwoTwoMarkedReference 0).extension.inl.range
  rw [Nat.card_congr he.symm.toEquiv]
  rw [Nat.card_congr (MonoidHom.ofInjective
    (sixteenTwoTwoMarkedReference 0).extension.inl_injective).symm.toEquiv]
  simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]

end Erdos1160
