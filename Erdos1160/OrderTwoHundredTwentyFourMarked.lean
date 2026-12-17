module

public import Erdos1160.OrderTwoHundredTwentyFour
import Erdos1160.NormalPrimeTwoPowerMarkedCover
import all Erdos1160.OrderNinetySixNormalThree
import all Erdos1160.OrderThirtyTwoRootMerge
import Erdos1160.NormalPrimeEightMarkedCover

/-!
# Marked order-32 complements at order 224
-/

@[expose] public section

namespace Erdos1160

private theorem normal_seven_order_two_hundred_twenty_four_le :
    gWith (HasNormalPrime 7) 224 ≤ 195 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 (MulAut (CyclicPrime 7)) := default
  obtain ⟨u⟩ := nonempty_sylow_two_cyclicPrime_mulEquiv (a := 1) (m := 3) Nat.prime_seven S
    (by decide) (by decide)
  change S ≃* CentralTwo at u
  exact (normal_prime_two_power_classes_le_of_marked_cover (a := 5)
    Nat.prime_seven (by decide) S u
    (fun j => rootModel (orderThirtyTwoMergeRep j))
    (fun j => rootCharacter (orderThirtyTwoMergeRep j))
    order_thirty_two_short_marked_cover).trans_eq (Nat.card_fin 195)

/-- The 195 marked order-32 complements and the normal Sylow two branch
give at most 297 groups of order 224. -/
theorem g_two_hundred_twenty_four_le_297 : g 224 ≤ 297 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A := classesWith (HasNormalPrime 7) 224
  let B := classesWith HasNormalSylowTwo 224
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 224} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_two_hundred_twenty_four_has_normal_sylow hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 195 := normal_seven_order_two_hundred_twenty_four_le
  have hB : B.ncard ≤ 102 :=
    (normal_sylow_two_thirty_two_prime_classes_le (p := 7) (Or.inr rfl)).trans
      (Nat.mul_le_mul_left 2 g_thirty_two_le_fifty_one)
  have hfin : (A ∪ B).Finite :=
    (classesWith_finite _ _).union (classesWith_finite _ _)
  exact (Set.ncard_le_ncard hsub hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add hA hB))

end Erdos1160

/--
info: 'Erdos1160.g_two_hundred_twenty_four_le_297' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_twenty_four_le_297
