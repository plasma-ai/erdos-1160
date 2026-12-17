module

public import Erdos1160.FreeCosetPrimeNormalizer
public import Erdos1160.Order11200SmallAction

public section

open Subgroup
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- A free action on fourteen cosets bounds the normalizer of a Sylow seven subgroup. -/
theorem false_of_order11200_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 11200) (hns : ¬ Group.IsSolvable G) : False := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1600) hG (by decide)
  obtain ⟨H, hH, hd⟩ := subgroup_index_fourteen_of_simple_order11200 G hG
  have hmul := H.card_mul_index
  rw [hd, hG] at hmul
  have hcard : Nat.card H = 800 := by omega
  have h := two_mul_normalizer_dvd_of_free_cosets P hP (k := 2) (by decide)
    (by rw [hG]; decide) H hH hd (by rw [hcard]; decide)
  obtain ⟨hr, hgt, hc, _⟩ := cross_sylow_count P (by rw [hG]; decide) hns hi
  have hmul := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hG] at hmul
  have he : 11200 / Nat.card (Sylow 7 G) = Nat.card (normalizer (P : Set G)) := by
    rw [← hmul, Nat.mul_div_cancel _ Nat.card_pos]
  have ht : ∀ r ∈ (1600 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 7] →
      ¬ (11200 / r) * 2 ∣ 7 ^ 2 * Nat.factorial 2 * (7 - 1) := by decide +kernel
  exact ht _ hr hgt hc (he ▸ h)

end Erdos1160.SeedFourteen
