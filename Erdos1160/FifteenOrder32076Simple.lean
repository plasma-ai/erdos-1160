module

public import Erdos1160.CrossSylowNormalizerAction
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SylowCore

public section

open Subgroup

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem simple_zero_32076 : gWith (fun G => IsSimpleGroup G) 32076 = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) 32076).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ 32076)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G,⟨hG,hi⟩,rfl⟩
  let : IsSimpleGroup G := hi
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hp : Nat.Prime 32076 := hG ▸ IsSimpleGroup.prime_card
    rcases (Nat.dvd_prime hp).mp (by decide : 2 ∣ 32076) with h | h <;> omega
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  obtain ⟨hP,hN,hr,hc⟩ := actual_incidence_conditions 0 (by decide : 2 < 32076) hG
    (by decide : 32076 = 11 * 2916) (by decide) hns P
  have test11 : ∀ r ∈ (2916 : ℕ).divisors, primeSylowIncidenceConditions 0 32076 11 r →
      r = 243 := by decide +kernel
  rw [test11 _ hr hc] at hN
  let Q : Sylow 3 G := default
  obtain ⟨_,hq⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 6) (k := 44) hG (by decide)
  obtain ⟨hs,hgt,hm,hf⟩ := cross_sylow_count Q (by rw [hG]; decide) hns hq
  have test3 : ∀ r ∈ (44 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 3] →
      (32 < r ∨ 32076 ∣ r.factorial) → r = 22 := by decide +kernel
  have h22 := test3 _ hs hgt hm (Or.inr (hG ▸ hf))
  have hfree (T : Sylow 3 G) : ¬ 11 ∣ Nat.card (normalizer (T : Set G)) := by
    have hh := (normalizer (T : Set G)).card_mul_index
    rw [← T.card_eq_index_normalizer,h22,hG] at hh
    omega
  have hd := two_mul_normalizer_dvd_of_free_cross_sylow P hP (by decide : 1 < 2)
    (by rw [hG]; decide) (q := 3) h22 hfree
  rw [hN] at hd
  exact (by decide : ¬ (32076 / 243) * 2 ∣ 11 ^ 2 * (2 : ℕ).factorial * (11 - 1)) hd

end Erdos1160.SeedFifteen
