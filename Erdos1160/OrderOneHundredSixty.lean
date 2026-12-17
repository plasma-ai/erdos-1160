module

public import Erdos1160.OrderNinetySixNormalThree
public import Erdos1160.OrderOneHundredSixtySplitBound
public import Erdos1160.OrderOneHundredSixtySylow

/-!
# An upper bound for groups of order 160

The two normal Sylow cases and the split groups with a nontrivial
order-five action account for all the classes.
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 5470 isomorphism classes of groups of order 160. -/
theorem g_one_hundred_sixty_le : g 160 ≤ 5470 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let A := classesWith (HasNormalPrime 5) 160
  let B := classesWith HasNormalSylowTwo 160
  let C := classesWith
    (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧ HasNontrivialOrderFiveSplit N E) 160
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 160} ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases h5 : HasNormalPrime 5 G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, h5⟩, rfl⟩)
    by_cases h2 : HasNormalSylowTwo G
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h2⟩, rfl⟩)
    obtain ⟨K, Q, hK, hQ, hsplit⟩ := order_one_hundred_sixty_mixed_split hG h5 h2
    exact Or.inr ⟨G, ⟨hG, K, hK, Q, hQ, hsplit⟩, rfl⟩
  have hA : A.ncard ≤ 3040 := (normal_prime_classes_le 5 32 (by decide)).trans
    (Nat.mul_le_mul_left 32 g_thirty_two_le_ninety_five)
  have hB : B.ncard ≤ 190 :=
    (normal_sylow_two_thirty_two_prime_classes_le (p := 5) (Or.inl rfl)).trans
      (Nat.mul_le_mul_left 2 g_thirty_two_le_ninety_five)
  have hC : C.ncard ≤ 2240 := order_one_hundred_sixty_nontrivial_five_split_classes_le
  have hfin : ((A ∪ B) ∪ C).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  calc
    _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (A ∪ B).ncard + C.ncard := Set.ncard_union_le _ _
    _ ≤ 5470 := Nat.add_le_add
      ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB)) hC

/--
info: 'Erdos1160.g_one_hundred_sixty_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_sixty_le

end Erdos1160
