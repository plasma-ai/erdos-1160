module

public import Erdos1160.BinaryFrattiniOddActions
public import Erdos1160.OrderNinetySixNormalThree
public import Erdos1160.OrderTwoHundredTwentyFourSylow

/-!
# An upper bound for groups of order 224

The normal Sylow seven branch contributes at most 32 actions per
complement class, and the normal Sylow two branch contributes at most two.
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 3230 isomorphism classes of groups of order 224. -/
theorem g_two_hundred_twenty_four_le : g 224 ≤ 3230 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A := classesWith (HasNormalPrime 7) 224
  let B := classesWith HasNormalSylowTwo 224
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 224} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_two_hundred_twenty_four_has_normal_sylow hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 3040 := (normal_prime_classes_le 7 32 (by decide)).trans
    (Nat.mul_le_mul_left 32 g_thirty_two_le_ninety_five)
  have hB : B.ncard ≤ 190 :=
    (normal_sylow_two_thirty_two_prime_classes_le (p := 7) (Or.inr rfl)).trans
      (Nat.mul_le_mul_left 2 g_thirty_two_le_ninety_five)
  have hfin : (A ∪ B).Finite :=
    (classesWith_finite _ _).union (classesWith_finite _ _)
  exact (Set.ncard_le_ncard hsub hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB))

/--
info: 'Erdos1160.g_two_hundred_twenty_four_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_two_hundred_twenty_four_le

end Erdos1160
