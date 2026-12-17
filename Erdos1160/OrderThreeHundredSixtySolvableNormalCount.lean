module

public import Erdos1160.OrderThreeHundredSixtySolvableNormal
public import Erdos1160.OrderThreeHundredSixtyNormalPrime
public import Erdos1160.OrderThreeHundredSixtyNormalFour
public import Erdos1160.OrderThreeHundredSixtyNormalNine
public import Erdos1160.OrderThreeHundredSixtyElementaryEight

/-!
# Groups of order 360 with a nontrivial solvable normal subgroup

A normal elementary abelian subgroup supplies a kernel of order two, three,
four, five, eight, or nine. The sum of the corresponding bounds covers this family.
-/

@[expose] public section

namespace Erdos1160

/-- At most 33,194 classes at order 360 have a nontrivial solvable normal subgroup. -/
theorem gWith_nontrivial_solvable_normal_order_three_hundred_sixty_le_33194 :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N)
      360 ≤ 33194 := by
  let A := classesWith (HasNormalPrime 2) 360
  let B := classesWith HasNormalThree 360
  let C := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) 360
  let D := classesWith (HasNormalPrime 5) 360
  let E := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧
    Nonempty (N ≃* Multiplicative (Fin 3 → ZMod 2))) 360
  let F := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 360
  have hcover : classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G,
      N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N) 360 ⊆ A ∪ (B ∪ (C ∪ (D ∪ (E ∪ F)))) := by
    rintro _ ⟨G, ⟨hG, K, hK, hne, hS⟩, rfl⟩
    let : K.Normal := hK
    let : Group.IsSolvable K := hS
    rcases order_three_hundred_sixty_solvable_normal_cases G hG K hne with
        h | h | h | h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))))
  have hfin : (A ∪ (B ∪ (C ∪ (D ∪ (E ∪ F))))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union ((classesWith_finite _ _).union
        ((classesWith_finite _ _).union (classesWith_finite _ _)))))
  have hA : A.ncard ≤ 1608 := normal_two_three_hundred_sixty_classes_le
  have hB : B.ncard ≤ 4608 := normal_three_three_hundred_sixty_classes_le_4608
  have hC : C.ncard ≤ 17280 := gWith_normal_four_order_three_hundred_sixty_le_17280
  have hD : D.ncard ≤ 3600 := normal_five_three_hundred_sixty_classes_le_3600
  have hE : E.ncard ≤ 18 := gWith_normal_elementary_eight_order_three_hundred_sixty_le
  have hF : F.ncard ≤ 6080 := gWith_normal_nine_order_three_hundred_sixty_le_6080
  have h₁ := Set.ncard_union_le A (B ∪ (C ∪ (D ∪ (E ∪ F))))
  have h₂ := Set.ncard_union_le B (C ∪ (D ∪ (E ∪ F)))
  have h₃ := Set.ncard_union_le C (D ∪ (E ∪ F))
  have h₄ := Set.ncard_union_le D (E ∪ F)
  have h₅ := Set.ncard_union_le E F
  exact (Set.ncard_le_ncard hcover hfin).trans (by omega)

/-- The six families also supply the original solvable-normal estimate. -/
theorem gWith_nontrivial_solvable_normal_order_three_hundred_sixty_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N)
      360 ≤ 534290 :=
  gWith_nontrivial_solvable_normal_order_three_hundred_sixty_le_33194.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.gWith_nontrivial_solvable_normal_order_three_hundred_sixty_le_33194' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nontrivial_solvable_normal_order_three_hundred_sixty_le_33194

/-- info: 'Erdos1160.gWith_nontrivial_solvable_normal_order_three_hundred_sixty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nontrivial_solvable_normal_order_three_hundred_sixty_le
