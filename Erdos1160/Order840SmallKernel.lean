module

public import Erdos1160.NormalPrime

import Erdos1160.OrderFourHundredTwenty
import Erdos1160.OrderTwoHundredTen
import all Erdos1160.SolvableOrderFourHundredEighty

/-!
# Groups of order 840 with small normal binary kernels

Quotients of orders 420 and 210 supply a normal subgroup of order seven.
At quotient order 105, a normal subgroup of order five lifts through
the kernel of order eight.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- Every group of order 105 has a normal subgroup of order five. -/
theorem exists_normal_five_of_card_one_hundred_five {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 105) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 5 := by
  obtain ⟨R, hRn, hR⟩ := exists_normal_seven_of_card_one_hundred_five hG
  let : R.Normal := hRn
  have hQ : Nat.card (G ⧸ R) = 5 * 3 := by
    rw [← R.index_eq_card, R.index_eq_card_div, hG, hR]
  obtain ⟨P, hPn, hP⟩ := exists_normal_prime_of_card_mul_of_lt Nat.prime_five
    (by decide : 0 < 3) (by decide) hQ
  refine normal_prime_of_quotient_prime R Nat.prime_five hR (by decide) ?_ P hPn hP
  intro d hd hm
  have hle := Nat.le_of_dvd (by decide : 0 < 7) hd
  change d % 5 = 1 % 5 at hm
  have hc : d = 1 ∨ d = 6 := by omega
  exact hc.resolve_right (fun h => (by decide : ¬ 6 ∣ 7) (h ▸ hd))

/-- A small normal binary kernel in a group of order 840 forces a normal
subgroup of order five or seven. -/
theorem order840_normal_five_or_seven_of_small_kernel (G : FiniteGrp.{0})
    (hG : Nat.card G = 840) (K : Subgroup G) [K.Normal]
    (hK : Nat.card K = 2 ∨ Nat.card K = 4 ∨ Nat.card K = 8) :
    HasNormalPrime 5 G ∨ HasNormalPrime 7 G := by
  rcases hK with hK | hK | hK
  · have hQ : Nat.card (G ⧸ K) = 420 := by
      rw [← K.index_eq_card, K.index_eq_card_div, hG, hK]
    obtain ⟨P, hPn, hP⟩ := exists_normal_seven_of_card_four_hundred_twenty hQ
    refine Or.inr (normal_prime_of_quotient_prime K Nat.prime_seven hK (by decide) ?_ P hPn hP)
    intro d hd hm
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    change d % 7 = 1 % 7 at hm
    omega
  · have hQ : Nat.card (G ⧸ K) = 210 := by
      rw [← K.index_eq_card, K.index_eq_card_div, hG, hK]
    obtain ⟨P, hPn, hP⟩ := exists_normal_seven_of_card_two_hundred_ten hQ
    refine Or.inr (normal_prime_of_quotient_prime K Nat.prime_seven hK (by decide) ?_ P hPn hP)
    intro d hd hm
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    change d % 7 = 1 % 7 at hm
    omega
  · have hQ : Nat.card (G ⧸ K) = 105 := by
      rw [← K.index_eq_card, K.index_eq_card_div, hG, hK]
    obtain ⟨P, hPn, hP⟩ := exists_normal_five_of_card_one_hundred_five hQ
    exact Or.inl (normal_prime_of_quotient_prime K Nat.prime_five hK (by decide)
      (unique_five_count_of_small_binary (Or.inr (Or.inr rfl))) P hPn hP)

end Erdos1160

/--
info: 'Erdos1160.order840_normal_five_or_seven_of_small_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order840_normal_five_or_seven_of_small_kernel
