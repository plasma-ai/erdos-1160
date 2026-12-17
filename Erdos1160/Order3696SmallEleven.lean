module

public import Erdos1160.NormalPrime
import Erdos1160.Order792Sylow
import Erdos1160.SmallSylowSuccessorImages
import Erdos1160.OrderTwoHundredSixtyFourCore
import Erdos1160.Order264SharpFor792
import Erdos1160.OrderFiveHundredTwentyEightSylow
import all Erdos1160.Order3276And3672NormalPrimes
import all Erdos1160.Order1716Sylow

/-!
# Normal Sylow eleven subgroups in the small kernels at order 3696
-/

public section

open Equiv Subgroup

namespace Erdos1160

private theorem order924_normal_eleven (G : FiniteGrp.{0}) (hG : Nat.card G = 924) :
    HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rcases normal_prime_or_sylow_successor_kernel (p := 11) (m := 84) (a := 77)
    (by decide) (by decide) (by decide +kernel) G hG with h | ⟨K, hn, hd, hp, him⟩
  · exact h
  have test : ∀ k ∈ (77 : ℕ).divisors, ¬ 11 ∣ k → 77 / k ∣ 110 → k = 7 := by decide +kernel
  let : K.Normal := hn
  exact lift_normal_prime_of_quotient hG K (test _ hd hp him) (by decide) (by decide +kernel)
    exists_normal_eleven_of_card_one_hundred_thirty_two

/-- The kernel of the Sylow-three action in degree four or seven supplies
a characteristic Sylow eleven subgroup. -/
theorem order3696_normal_eleven_of_small_kernel (G : FiniteGrp.{0}) (hG : Nat.card G = 3696)
    (K : Subgroup G) [K.Normal] (h11 : 11 ∣ Nat.card K)
    (hd : Nat.card K ∣ 924 ∨ Nat.card K ∣ 528) : HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hall : Nat.card K ∣ 3696 := hG ▸ K.card_subgroup_dvd_card
  have hmem := Nat.mem_divisors.mpr ⟨hall, (by decide : 3696 ≠ 0)⟩
  have hpow : ∀ k ∈ (3696 : ℕ).divisors, 11 ∣ k → 11 ^ k.factorization 11 = 11 := by decide +kernel
  apply lift_normal_prime_sylow K (hpow _ hmem h11)
  have test : ∀ k ∈ (3696 : ℕ).divisors, 11 ∣ k → (k ∣ 924 ∨ k ∣ 528) →
      k = 132 ∨ k = 264 ∨ k = 528 ∨ k = 924 ∨
        ∀ d ∈ (k / 11).divisors, d ≡ 1 [MOD 11] → d = 1 := by decide +kernel
  rcases test _ hmem h11 hd with h | h | h | h | h
  · exact exists_normal_eleven_of_card_one_hundred_thirty_two (FiniteGrp.of K) h
  · exact order_two_hundred_sixty_four_has_normal_eleven (FiniteGrp.of K) h
  · exact has_normal_eleven_of_card_five_hundred_twenty_eight (FiniteGrp.of K) h
  · exact order924_normal_eleven (FiniteGrp.of K) h
  · let P : Sylow 11 K := default
    have hP : Nat.card P = 11 := P.card_eq_multiplicity.trans (hpow _ hmem h11)
    have hi : P.index = Nat.card K / 11 := by rw [P.toSubgroup.index_eq_card_div, hP]
    have hc := h _ (Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, hi ▸ P.toSubgroup.index_ne_zero_of_finite⟩)
      (card_sylow_modEq_one 11 K)
    let : Subsingleton (Sylow 11 K) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact ⟨P.toSubgroup, P.normal_of_subsingleton, hP⟩

/-- The degree-twelve Sylow eleven action has a kernel of order 14 or 28.
Its quotient already has a normal Sylow eleven subgroup. -/
theorem order3696_normal_eleven_of_degree_twelve (G : FiniteGrp.{0}) (hG : Nat.card G = 3696)
    [Fact (Nat.Prime 11)] (h : Nat.card (Sylow 11 G) = 12) : HasNormalPrime 11 G := by
  classical
  let P : Sylow 11 G := default
  let : Fintype (Sylow 11 G) := Fintype.ofFinite _
  have hX : Fintype.card (Sylow 11 G) = 11 + 1 := Nat.card_eq_fintype_card.symm.trans h
  have hP (T : Sylow 11 G) : Nat.card T = 11 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 336) hG (by decide)).1
  let K := (MulAction.toPermHom G (Sylow 11 G)).ker
  obtain ⟨hd, hp, him⟩ := sylow_prime_action_kernel_divisors P hP h (by decide : 1 < 12)
    (show 308 * 12 = Nat.card G by rw [hG]) (b := 110) (fun s hs _ =>
      card_normalizer_prime_perm_succ_dvd (by decide : Nat.Prime 11) hX (zpowers s) ((Nat.card_zpowers s).trans hs))
  have test : ∀ k ∈ (308 : ℕ).divisors, ¬ 11 ∣ k → 308 / k ∣ 110 → k = 14 ∨ k = 28 := by decide +kernel
  rcases test _ hd hp him with he | he
  · exact lift_normal_prime_of_quotient hG K he (by decide) (by decide +kernel)
      order_two_hundred_sixty_four_has_normal_eleven
  · exact lift_normal_prime_of_quotient hG K he (by decide) (by decide +kernel)
      exists_normal_eleven_of_card_one_hundred_thirty_two

end Erdos1160
