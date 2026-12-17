module

public import Erdos1160.CrossSylowAction
public import Erdos1160.SeedFourteenAdditionalIncidenceRows
import all Erdos1160.SeedFourteenAdditionalIncidenceRows
import all Erdos1160.PrimeSylowNormalizerIncidence

public section

open Subgroup Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem nonsolvable_zero_15680 : gWith (fun G => ¬ Group.IsSolvable G) 15680 = 0 := by
  apply zero_of_additional_exclusions (by decide) {15680} (by decide +kernel)
  intro G _ hns hg
  have hG := mem_singleton.mp hg
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 7 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 320) hG (by decide)
  obtain ⟨hr, hgt, hm, hf⟩ := cross_sylow_count P (by rw [hG]; decide) hns hi
  have hc := actual_prime_square_normalizer_not_coprime P hP hi hns
  have ht : ∀ r ∈ (320 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 7] →
      (32 < r ∨ 15680 ∣ r.factorial) → (320 / r).Coprime ((7 ^ 2 - 1) * (7 ^ 2 - 7)) := by decide +kernel
  exact hc (ht _ hr hgt hm (Or.inr (hG ▸ hf)))

theorem nonsolvable_zero_10692 : gWith (fun G => ¬ Group.IsSolvable G) 10692 = 0 := by
  apply zero_of_additional_exclusions (by decide) {10692} (by decide +kernel)
  intro G _ hns hg
  have hG := mem_singleton.mp hg
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  obtain ⟨hP, hN, hr, hc⟩ := actual_incidence_conditions 2 (by decide : 2 < 10692) hG
    (by decide : 10692 = 11 * 972) (by decide) hns P
  have ht : ∀ r ∈ (972 : ℕ).divisors, primeSylowIncidenceConditions 2 10692 11 r → r = 243 := by decide +kernel
  rw [ht _ hr hc] at hN
  let Q : Sylow 3 G := default
  obtain ⟨_, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 5) (k := 44) hG (by decide)
  obtain ⟨hs, hgt, hm, hf⟩ := cross_sylow_count Q (by rw [hG]; decide) hns hi
  have test : ∀ r ∈ (44 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 3] →
      (32 < r ∨ 10692 ∣ r.factorial) → r = 22 := by decide +kernel
  have h22 := test _ hs hgt hm (Or.inr (hG ▸ hf))
  have hfree (T : Sylow 3 G) : ¬ 11 ∣ Nat.card (normalizer (T : Set G)) := by
    have hh := (normalizer (T : Set G)).card_mul_index
    rw [← T.card_eq_index_normalizer, h22, hG] at hh
    omega
  have hd := two_mul_normalizer_dvd_of_free_cross_sylow P hP (by decide : 1 < 2)
    (by rw [hG]; decide) (q := 3) h22 hfree
  rw [hN] at hd
  exact (by decide : ¬ (10692 / 243) * 2 ∣ 11 ^ 2 * (2 : ℕ).factorial * (11 - 1)) hd

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_zero_10692' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_zero_10692
