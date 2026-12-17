module

public import Erdos1160.Order6912MixedCore
public import Erdos1160.Order6912Normal

public section

namespace Erdos1160

/-- An upper bound for the number of isomorphism classes at order 6912. -/
theorem g_order6912_le : g 6912 ≤ 37158760285924638246751531 := by
  let A := classesWith HasNormalSylowTwo 6912
  let B := classesWith HasNormalTernarySubgroup 6912
  let C := classesWith (TernaryHallCoreExtension 7 1) 6912
  let D := classesWith (TernaryHallCoreExtension 6 2) 6912
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 6912} ⊆ (A ∪ B) ∪ (C ∪ D) := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases htwo : HasNormalSylowTwo G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, htwo⟩, rfl⟩)
    by_cases hodd : HasNormalTernarySubgroup G
    · exact Or.inl (Or.inr ⟨G, ⟨hG, hodd⟩, rfl⟩)
    obtain ⟨P, b, hb, hK, hQ, hH⟩ := order6912_core_cases G hG htwo hodd
    have he := extensionOfKernelOrder_of_quotient P.normalCore (MulEquiv.refl _)
    rw [hK] at he
    rcases hb with rfl | rfl
    · exact Or.inr (Or.inl ⟨G, ⟨hG, FiniteGrp.of (G ⧸ P.normalCore), hQ, hH, he⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨G, ⟨hG, FiniteGrp.of (G ⧸ P.normalCore), hQ, hH, he⟩, rfl⟩)
  calc
    _ ≤ ((A ∪ B) ∪ (C ∪ D)).ncard := Set.ncard_le_ncard hcover
      (((classesWith_finite _ _).union (classesWith_finite _ _)).union
        ((classesWith_finite _ _).union (classesWith_finite _ _)))
    _ ≤ (A ∪ B).ncard + (C ∪ D).ncard := Set.ncard_union_le _ _
    _ ≤ (A.ncard + B.ncard) + (C.ncard + D.ncard) :=
      Nat.add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _)
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add order6912_normal_two_le order6912_normal_odd_le)
      (Nat.add_le_add order6912_mixed_one_le order6912_mixed_two_le)

end Erdos1160

/-- info: 'Erdos1160.g_order6912_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order6912_le
