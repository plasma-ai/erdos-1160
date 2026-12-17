module

public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order792Sylow
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.Order264SharpFor792
import Erdos1160.Order1980Simple
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability

/-!
# Simple divisors and degree-twelve actions at order 3960
-/

@[expose] public section

open Finset Subgroup Equiv

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisor_cases : ∀ m ∈ (3960 : ℕ).divisors,
    m ∣ 2400 ∨ m = 264 ∨ m = 1980 ∨ m ∈ ({360, 660, 1320, 3960} : Finset ℕ) ∨
    m.primeFactors.card ≤ 2 ∨
    ∃ p ∈ m.primeFactors, ∀ d ∈ (m / p ^ m.factorization p).divisors, d ≡ 1 [MOD p] →
      d = 1 ∨ (d ≤ 12 ∧ ¬ m ∣ d.factorial) ∨ (m.factorization p = 1 ∧
        ((m / d).Coprime (p - 1) ∨ (d = p + 1 ∧ ¬ m / d ∣ p * (p - 1)))) := by
  decide +kernel

/-- The five possible nonsolvable simple divisor orders of 3960. -/
theorem card_cases_of_simple_dvd_3960 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ 3960) :
    Nat.card G ∈ ({60, 360, 660, 1320, 3960} : Finset ℕ) := by
  rcases divisor_cases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with
    h2400 | h264 | h1980 | h | htwo | ⟨p, hp, hcert⟩
  · rw [card_eq_sixty_of_simple_dvd_2400 G hns h2400]
    decide
  · exact (false_of_proper_normal_size (order_two_hundred_sixty_four_has_normal_eleven G h264)
      (by decide) (by rw [h264]; decide)).elim
  · exact (order1980_not_simple h1980 inferInstance).elim
  · exact mem_insert_of_mem h
  · exact (hns (isSolvable_of_primeFactors_card_le_two G htwo)).elim
  · obtain ⟨d, hd, hm, hgt, hfac, hprime⟩ := exists_simple_sylow_count hns rfl hp
    rcases hcert d hd hm with h | ⟨_, h⟩ | ⟨he, hc | ⟨hs, hdiv⟩⟩
    · omega
    · exact (h hfac).elim
    · exact ((hprime he).1 hc).elim
    · exact (hdiv ((hprime he).2 hs)).elim

/-- No group of order 3960 embeds in the symmetric group on twelve points. -/
theorem not_injective_perm_twelve_of_card_3960 {G X : Type*} [Group G] [Finite G] [Fintype X]
    (hG : Nat.card G = 3960) (hX : Fintype.card X = 12) (f : G →* Perm X) :
    ¬ Function.Injective f := by
  classical
  intro hf
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  let N := normalizer (P : Set G)
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 360) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 360 := hi ▸ P.card_dvd_index
  have hm : Nat.card N * Nat.card (Sylow 11 G) = 3960 := by
    rw [P.card_eq_index_normalizer, card_mul_index, hG]
  let C := P.toSubgroup.map f
  have hC : Nat.card C = 11 := (card_map_of_injective hf).trans hP
  have hN : Nat.card N ∣ 110 := by
    rw [← card_map_of_injective (K := N) hf]
    exact (card_dvd_of_le (le_normalizer_map f (H := P.toSubgroup))).trans
      (card_normalizer_prime_perm_succ_dvd (by decide : Nat.Prime 11) hX C hC)
  have htest : ∀ d ∈ (360 : ℕ).divisors, d ≡ 1 [MOD 11] → d = 1 ∨ d = 12 ∨ d = 45 := by
    decide +kernel
  rcases htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 11 G) with h | h | h
  · rw [h] at hm
    have hn : Nat.card N = 3960 := by omega
    exact (by decide : ¬ 3960 ∣ 110) (hn ▸ hN)
  · rw [h] at hm
    have hn : Nat.card N = 330 := by omega
    exact (by decide : ¬ 330 ∣ 110) (hn ▸ hN)
  · rw [h] at hm
    have hn : Nat.card N = 88 := by omega
    exact (by decide : ¬ 88 ∣ 110) (hn ▸ hN)

end Erdos1160
