module

public import Erdos1160.OrderSevenHundredSixtyEightDihedral
public import Erdos1160.OrderSevenHundredSixtyEightSylow
public import Erdos1160.Order768NormalSylowBudget
public import Erdos1160.Order768NormalThreeMarkedMixedCount
public import Erdos1160.Order768SymmetricFour

/-!
# The group count at order 768

The two normal Sylow families and the symmetric and dihedral quotient
families cover all groups of this order.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

/-- Bound the classes with both Sylow subgroups nonnormal by the two quotient families. -/
private theorem mixed_sylow_order768_classes_le :
    gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 768 ≤
      3345492992 := by
  let S := classesWith (ExtensionOfKernelOrder 32 (Perm (Fin 4))) 768
  let D := classesWith
    (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 128 ∧ HasAtMostFixedDihedralRotation N 8 E) 768
  have hcover : classesWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 768 ⊆ S ∪ D := by
    rintro _ ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩
    rcases order_seven_hundred_sixty_eight_mixed_core_cases G hG htwo hthree with ⟨f, hf, hk⟩ | hfix
    · have he := extensionOfKernelOrder_of_quotient f.ker
        (QuotientGroup.quotientKerEquivOfSurjective f hf)
      rw [hk] at he
      exact Or.inl ⟨G, ⟨hG, he⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hfix⟩, rfl⟩
  calc
    _ ≤ (S ∪ D).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ S.ncard + D.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add gWith_order768_symmetric_four_le
      gWith_order_seven_hundred_sixty_eight_dihedral_le

/-- The order-768 bound with a separate count for the normal Sylow-two family. -/
theorem g_order768_le_of_normal_two_count {B : ℕ}
    (hY : gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 768 ≤ B) :
    g 768 ≤ 15856038946 + B + 3345492992 := by
  let X := classesWith HasNormalThree 768
  let Y := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 768
  let Z := classesWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 768
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 768} ⊆ (X ∪ Y) ∪ Z := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hthree : HasNormalThree G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, hthree⟩, rfl⟩)
    · by_cases htwo : HasNormalSylowTwo G
      · exact Or.inl (Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩)
      · exact Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩
  have hfin : ((X ∪ Y) ∪ Z).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  calc
    g 768 ≤ ((X ∪ Y) ∪ Z).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ X.ncard + Y.ncard + Z.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add
      (Nat.add_le_add
        (order768_normal_three_classes_le order768_normal_three_rank_five_mixed_complement_classes_le)
        hY)
      mixed_sylow_order768_classes_le

/-- At most 27,714,543,807 group isomorphism classes have order 768. -/
theorem g_seven_hundred_sixty_eight_le : g 768 ≤ 27714543807 :=
  g_order768_le_of_normal_two_count order768_normal_sylow_two_nonnormal_three_classes_le

/-- info: 'Erdos1160.g_seven_hundred_sixty_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_seven_hundred_sixty_eight_le

end Erdos1160
