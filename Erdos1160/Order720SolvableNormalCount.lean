module

public import Erdos1160.Order720ElementaryEight
public import Erdos1160.Order720ElementarySixteen
public import Erdos1160.Order720NormalFour
public import Erdos1160.Order720NormalNine
public import Erdos1160.Order720PrimeCounts
public import Erdos1160.Order720SolvableNormal

/-!
# Groups of order 720 with a nontrivial solvable normal subgroup
-/

@[expose] public section

namespace Erdos1160

/-- At most 758,611,376 classes at order 720 have a nontrivial solvable normal subgroup. -/
theorem gWith_order720_nontrivial_solvable_normal_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N)
      720 ≤ 758611376 := by
  let A := classesWith (HasNormalPrime 2) 720
  let B := classesWith (HasNormalPrime 3) 720
  let C := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) 720
  let D := classesWith (HasNormalPrime 5) 720
  let E := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧
    Nonempty (N ≃* Multiplicative (Fin 3 → ZMod 2))) 720
  let F := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧
    Nonempty (N ≃* Multiplicative (Fin 4 → ZMod 2))) 720
  let H := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 720
  have hcover : classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G,
      N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N) 720 ⊆ A ∪ (B ∪ (C ∪ (D ∪ (E ∪ (F ∪ H))))) := by
    rintro _ ⟨G, ⟨hG, K, hK, hne, hS⟩, rfl⟩
    let : K.Normal := hK
    let : Group.IsSolvable K := hS
    rcases order720_solvable_normal_cases G hG K hne with h | h | h | h | h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)))))
  have hfin : (A ∪ (B ∪ (C ∪ (D ∪ (E ∪ (F ∪ H)))))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union ((classesWith_finite _ _).union
        ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _))))))
  have hA : A.ncard ≤ 356754560 := gWith_order720_normal_two_le
  have hB : B.ncard ≤ 439536 := gWith_order720_normal_three_le
  have hC : C.ncard ≤ 200060928 := gWith_order720_normal_four_le
  have hD : D.ncard ≤ 2490048 := gWith_order720_normal_five_le
  have hE : E.ncard ≤ 162570240 := gWith_order720_normal_elementary_eight_le
  have hF : F.ncard ≤ 3265920 := gWith_order720_normal_elementary_sixteen_le
  have hH : H.ncard ≤ 33030144 := gWith_order720_normal_nine_le
  have h₁ := Set.ncard_union_le A (B ∪ (C ∪ (D ∪ (E ∪ (F ∪ H)))))
  have h₂ := Set.ncard_union_le B (C ∪ (D ∪ (E ∪ (F ∪ H))))
  have h₃ := Set.ncard_union_le C (D ∪ (E ∪ (F ∪ H)))
  have h₄ := Set.ncard_union_le D (E ∪ (F ∪ H))
  have h₅ := Set.ncard_union_le E (F ∪ H)
  have h₆ := Set.ncard_union_le F H
  exact (Set.ncard_le_ncard hcover hfin).trans (by omega)

end Erdos1160

/-- info: 'Erdos1160.gWith_order720_nontrivial_solvable_normal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order720_nontrivial_solvable_normal_le
