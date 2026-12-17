module

public import Erdos1160.OrderOneHundredNinetyTwoRankBudget
public import Erdos1160.OrderOneHundredNinetyTwoSylow
public import Erdos1160.OrderOneHundredNinetyTwoSymmetricFour

/-!
# The mixed Sylow estimate at order 192

When neither Sylow subgroup is normal, the symmetric quotient has kernel
of order eight or the dihedral quotient has a rotation fixing two elements
of its kernel of order thirty-two.
-/

@[expose] public section

open Equiv GroupExtension

namespace Erdos1160

/-- The dihedral family at order 192 with two points fixed by the rotation. -/
def OrderOneHundredNinetyTwoFixedRotation (G : FiniteGrp.{0}) : Prop :=
  ∃ K : FiniteGrp.{0}, Nat.card K = 32 ∧
    ∃ S : GroupExtension K G (DihedralGroup 3), ∃ d : S.DihedralLifts,
      Nat.card {x : K // S.conjAct d.rotation x = x} = 2

/-- Add the verified symmetric-quotient allowance to the dihedral budget. -/
theorem gWith_order_one_hundred_ninety_two_mixed_le
    (hfixed : gWith OrderOneHundredNinetyTwoFixedRotation 192 ≤ 6240) :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤ 7648 := by
  let A := classesWith (ExtensionOfKernelOrder 8 (Perm (Fin 4))) 192
  let B := classesWith OrderOneHundredNinetyTwoFixedRotation 192
  have hcover : classesWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩
    rcases order_one_hundred_ninety_two_mixed_core_cases G hG htwo hthree with
      ⟨f, hf, hk⟩ | hfixed
    · have he := extensionOfKernelOrder_of_quotient f.ker (QuotientGroup.quotientKerEquivOfSurjective f hf)
      rw [hk] at he
      exact Or.inl ⟨G, ⟨hG, he⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hfixed⟩, rfl⟩
  have hA : A.Finite := classesWith_finite _ _
  have hB : B.Finite := classesWith_finite _ _
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover (hA.union hB)
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 1408 + 6240 := Nat.add_le_add gWith_symmetric_four_kernel_eight_le hfixed
    _ = 7648 := rfl

/-- The remaining rank caps and fixed-rotation count suffice at order 192. -/
theorem g_one_hundred_ninety_two_le_of_rank_and_fixed_rotation
    (h2 : orderSixtyFourRankCount 2 ≤ 205) (h3 : orderSixtyFourRankCount 3 ≤ 717)
    (h4 : orderSixtyFourRankCount 4 ≤ 137)
    (hfixed : gWith OrderOneHundredNinetyTwoFixedRotation 192 ≤ 6240) :
    g 192 ≤ 20940 :=
  g_one_hundred_ninety_two_le_of_middle_rank_caps h2 h3 h4
    ((gWith_order_one_hundred_ninety_two_mixed_le hfixed).trans (by decide))

end Erdos1160

/-- info: 'Erdos1160.gWith_order_one_hundred_ninety_two_mixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order_one_hundred_ninety_two_mixed_le

/-- info: 'Erdos1160.g_one_hundred_ninety_two_le_of_rank_and_fixed_rotation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_ninety_two_le_of_rank_and_fixed_rotation
