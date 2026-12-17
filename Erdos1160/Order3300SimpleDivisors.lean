module

public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order792Sylow

/-!
# Simple divisors and degree-twelve actions at order 3300
-/

@[expose] public section

open Finset Subgroup Equiv

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisor_cases : ∀ m ∈ (3300 : ℕ).divisors,
    m = 60 ∨ m = 660 ∨ m.primeFactors.card ≤ 2 ∨
    ∃ p ∈ m.primeFactors, ∀ d ∈ (m / p ^ m.factorization p).divisors, d ≡ 1 [MOD p] →
      d = 1 ∨ (d ≤ 12 ∧ ¬ m ∣ d.factorial) ∨ (m.factorization p = 1 ∧
        ((m / d).Coprime (p - 1) ∨ (d = p + 1 ∧ ¬ m / d ∣ p * (p - 1)))) := by
  decide +kernel

/-- Every nonsolvable simple divisor of 3300 has order 60 or 660. -/
theorem card_cases_of_simple_dvd_3300 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ 3300) : Nat.card G = 60 ∨ Nat.card G = 660 := by
  rcases divisor_cases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | htwo | ⟨p, hp, hcert⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact (hns (isSolvable_of_primeFactors_card_le_two G htwo)).elim
  · obtain ⟨d, hd, hm, hgt, hfac, hprime⟩ := exists_simple_sylow_count hns rfl hp
    rcases hcert d hd hm with h | ⟨_, h⟩ | ⟨he, hc | ⟨hs, hdiv⟩⟩
    · omega
    · exact (h hfac).elim
    · exact ((hprime he).1 hc).elim
    · exact (hdiv ((hprime he).2 hs)).elim

/-- No group of order 3300 embeds in the symmetric group on twelve points. -/
theorem not_injective_perm_twelve_of_card_3300 {G X : Type*} [Group G] [Finite G] [Fintype X]
    (hG : Nat.card G = 3300) (hX : Fintype.card X = 12) (f : G →* Perm X) :
    ¬ Function.Injective f := by
  classical
  intro hf
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  let N := normalizer (P : Set G)
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 300) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 300 := hi ▸ P.card_dvd_index
  have hm : Nat.card N * Nat.card (Sylow 11 G) = 3300 := by
    rw [P.card_eq_index_normalizer, card_mul_index, hG]
  let C := P.toSubgroup.map f
  have hC : Nat.card C = 11 := (card_map_of_injective hf).trans hP
  have hN : Nat.card N ∣ 110 := by
    rw [← card_map_of_injective (K := N) hf]
    exact (card_dvd_of_le (le_normalizer_map f (H := P.toSubgroup))).trans
      (card_normalizer_prime_perm_succ_dvd (by decide : Nat.Prime 11) hX C hC)
  have htest : ∀ d ∈ (300 : ℕ).divisors, d ≡ 1 [MOD 11] → d = 1 ∨ d = 12 ∨ d = 100 := by
    decide +kernel
  rcases htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 11 G) with h | h | h
  · rw [h] at hm
    have hn : Nat.card N = 3300 := by omega
    exact (by decide : ¬ 3300 ∣ 110) (hn ▸ hN)
  · rw [h] at hm
    have hn : Nat.card N = 275 := by omega
    exact (by decide : ¬ 275 ∣ 110) (hn ▸ hN)
  · rw [h] at hm
    have hn : Nat.card N = 33 := by omega
    exact (by decide : ¬ 33 ∣ 110) (hn ▸ hN)

end Erdos1160
