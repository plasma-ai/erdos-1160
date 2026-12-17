module

public import Erdos1160.Classes
import Erdos1160.OrderFourHundredFortyEightSylow
import Erdos1160.OrderSixtyFourCount
import Erdos1160.SmallPrimeNormalTwo

/-!
# An upper bound for groups of order four hundred forty-eight

There is a normal Sylow subgroup of order seven or sixty-four.
The corresponding action counts give the bound.
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 4,442,880 isomorphism classes of groups of order 448. -/
theorem g_four_hundred_forty_eight_le : g 448 ≤ 4442880 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A := classesWith (HasNormalPrime 7) 448
  let B := classesWith HasNormalSylowTwo 448
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 448} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_four_hundred_forty_eight_has_normal_sylow hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 68352 := (normal_prime_classes_le 7 64 (by decide)).trans
    (Nat.mul_le_mul_left 64 g_sixty_four_le_1068)
  have hB : B.ncard ≤ 4374528 :=
    (normal_sylow_two_small_prime_classes_le (p := 7) (a := 6) (Or.inr (Or.inl rfl))).trans
      (Nat.mul_le_mul_left (4 ^ 6) g_sixty_four_le_1068)
  have hfin : (A ∪ B).Finite :=
    (classesWith_finite _ _).union (classesWith_finite _ _)
  exact (Set.ncard_le_ncard hsub hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB))

/-- info: 'Erdos1160.g_four_hundred_forty_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_four_hundred_forty_eight_le

end Erdos1160
