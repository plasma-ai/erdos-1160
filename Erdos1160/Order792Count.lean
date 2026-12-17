module

public import Erdos1160.Order792Sylow

import Erdos1160.Order264SharpFor792
import Erdos1160.OrderSeventyTwoFifty
import Erdos1160.OrderSixtyNormalFive
import all Erdos1160.SolvableOrderFourHundredEighty

/-!
# The group count at order 792

A quotient by a normal subgroup of order three has a normal Sylow
eleven subgroup. Its preimage has a characteristic subgroup of order
eleven, so every group of order 792 has a normal Sylow eleven subgroup.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- Every group of order 792 has a normal subgroup of order eleven. -/
theorem order792_has_normal_eleven (G : FiniteGrp.{0}) (hG : Nat.card G = 792) :
    HasNormalPrime 11 G := by
  rcases order792_normal_eleven_or_three G hG with h | ⟨N, hn, hN⟩
  · exact h
  · let : N.Normal := hn
    have hQ : Nat.card (G ⧸ N) = 264 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    obtain ⟨P, hp, hP⟩ :=
      order_two_hundred_sixty_four_has_normal_eleven (FiniteGrp.of (G ⧸ N)) hQ
    apply normal_prime_of_quotient_prime N (by decide : Nat.Prime 11) hN (by decide) _ P hp hP
    intro d hd hm
    have hle := Nat.le_of_dvd (by decide : 0 < 3) hd
    change d % 11 = 1 at hm
    omega

private theorem card_order_seventy_two_actions_on_eleven_le (P : FiniteGrp.{0})
    (hP : Nat.card P = 72) :
    Nat.card (P →* MulAut (CyclicPrime 11)) ≤ 8 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let S : Sylow 3 P := default
  obtain ⟨hS, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 8) hP (by decide)
  have hcop : (Nat.card S).Coprime (11 - 1) := by rw [hS]; decide
  exact (card_actions_on_prime_le_index_of_coprime 11 (S : Subgroup P) hcop).trans_eq hidx

/-- At most 400 isomorphism classes of groups have order 792. -/
theorem order792_le : g 792 ≤ 400 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 792} =
      {G : FiniteGrp.{0} | Nat.card G = 792 ∧ HasNormalPrime 11 G} := by
    ext G
    exact ⟨fun h => ⟨h, order792_has_normal_eleven G h⟩, And.left⟩
  calc
    g 792 = gWith (HasNormalPrime 11) 792 := by unfold g gWith; rw [horders]
    _ ≤ 8 * g 72 := normal_prime_classes_le_of_actions_le 11 72 8 (by decide)
      card_order_seventy_two_actions_on_eleven_le
    _ ≤ 400 := Nat.mul_le_mul_left 8 g_seventy_two_le_fifty

end Erdos1160

/-- info: 'Erdos1160.order792_has_normal_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order792_has_normal_eleven

/-- info: 'Erdos1160.order792_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order792_le
