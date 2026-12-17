module

public import Erdos1160.OrderOneHundredNinetyTwoRotationBudget
public import Erdos1160.OrderOneHundredNinetyTwoSymmetricFourSharp
import all Erdos1160.OrderOneHundredNinetyTwoSharp

/-!
# Combining the sharp order-192 Sylow counts
-/

@[expose] public section

open CategoryTheory Equiv GroupExtension

namespace Erdos1160

private theorem sharp_mixed_count_le :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤ 1672 := by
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
    _ ≤ 1672 := Nat.add_le_add
      gWith_symmetric_four_kernel_eight_le_664 gWith_order_one_hundred_ninety_two_dihedral_le_1008

/-- The deduplicated kernels and fixed relator counts give at most
5,648 isomorphism classes at order 192. -/
theorem g_one_hundred_ninety_two_le_5648 : g 192 ≤ 5648 := by
  classical
  let A := classesWith HasNormalThree 192
  let B := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192
  let C := classesWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 192} ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hthree : HasNormalThree G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, hthree⟩, rfl⟩)
    · by_cases htwo : HasNormalSylowTwo G
      · exact Or.inl (Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩)
      · exact Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩
  have hfinite : ((A ∪ B) ∪ C).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  calc
    _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover hfinite
    _ ≤ A.ncard + B.ncard + C.ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 5648 := Nat.add_le_add (normal_count_le deduplicated_rank_caps) sharp_mixed_count_le

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_ninety_two_le_5648' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_ninety_two_le_5648
