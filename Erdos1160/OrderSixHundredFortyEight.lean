module

public import Erdos1160.Definitions

import Erdos1160.OrderSixHundredFortyEightElementaryExtensions
import Erdos1160.OrderSixHundredFortyEightNormalEightyOne
import Erdos1160.OrderSixHundredFortyEightSylow
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.OrderTwoHundredSixteen

/-!
# An upper bound for groups of order 648

Count the three families from the Sylow action: normal Sylow three,
normal order three, and an elementary abelian normal subgroup of order 27.
-/

@[expose] public section

namespace Erdos1160

private theorem gWith_normal_three_six_hundred_forty_eight_le :
    gWith HasNormalThree 648 ≤ 82505304 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := normal_prime_le_of_fixed_quotient_bound 3 216 5832 fun Q hQ => by
    let P : Sylow 3 Q := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 3) (k := 8) hQ (by decide)
    have hA : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 8 :=
      (card_actions_on_prime_le_index_of_coprime 3 (P : Subgroup Q)
        (by rw [hP]; decide)).trans_eq hi
    have he := prime_kernel_extensions_le_of_sylow_restriction 3 8 3 8 Q hQ (by decide) hA
    have hbound : 8 * 3 ^ ((3 : ℕ) + 1).choose 2 = 5832 := by decide
    simpa only [hQ, hbound] using he
  exact h.trans (Nat.mul_le_mul_left 5832 g_two_hundred_sixteen_le)

/-- There are at most 1,281,913,496 groups of order 648 up to isomorphism. -/
theorem g_six_hundred_forty_eight_le : g 648 ≤ 1281913496 := by
  let A := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 81) 648
  let B := classesWith HasNormalThree 648
  let C := classesWith (fun G : FiniteGrp.{0} =>
    ∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* Multiplicative (Fin 3 → ZMod 3))) 648
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 648} ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_six_hundred_forty_eight_normal_eighty_one_or_three_or_elementary_twenty_seven G hG
      with h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
  have hfin : (A ∪ (B ∪ C)).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _))
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ A.ncard + (B ∪ C).ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + (B.ncard + C.ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 1281913496 := Nat.add_le_add normal_eighty_one_order_six_hundred_forty_eight_le
      (Nat.add_le_add gWith_normal_three_six_hundred_forty_eight_le
        gWith_elementary_twenty_seven_six_hundred_forty_eight_le)

end Erdos1160

/-- info: 'Erdos1160.g_six_hundred_forty_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_six_hundred_forty_eight_le
