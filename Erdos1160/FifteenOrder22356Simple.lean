module

public import Erdos1160.CrossSylowNormalizerAction
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SylowCore

public section

open Subgroup

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem simple_zero_22356 : gWith (fun G => IsSimpleGroup G) 22356 = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) 22356).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ 22356)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G,⟨hG,hi⟩,rfl⟩
  let : IsSimpleGroup G := hi
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hp : Nat.Prime 22356 := hG ▸ IsSimpleGroup.prime_card
    rcases (Nat.dvd_prime hp).mp (by decide : 2 ∣ 22356) with h | h <;> omega
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let P : Sylow 23 G := default
  obtain ⟨hP,hN,hr,hc⟩ := actual_incidence_conditions 0 (by decide : 2 < 22356) hG
    (by decide : 22356 = 23 * 972) (by decide) hns P
  have test23 : ∀ r ∈ (972 : ℕ).divisors, primeSylowIncidenceConditions 0 22356 23 r →
      r = 162 := by decide +kernel
  rw [test23 _ hr hc] at hN
  let Q : Sylow 3 G := default
  obtain ⟨_,hq⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 5) (k := 92) hG (by decide)
  obtain ⟨hs,hgt,hm,hf⟩ := cross_sylow_count Q (by rw [hG]; decide) hns hq
  have test3 : ∀ r ∈ (92 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 3] →
      (32 < r ∨ 22356 ∣ r.factorial) → r = 46 := by decide +kernel
  have h46 := test3 _ hs hgt hm (Or.inr (hG ▸ hf))
  have hfree (T : Sylow 3 G) : ¬ 23 ∣ Nat.card (normalizer (T : Set G)) := by
    have hh := (normalizer (T : Set G)).card_mul_index
    rw [← T.card_eq_index_normalizer,h46,hG] at hh
    omega
  have hd := two_mul_normalizer_dvd_of_free_cross_sylow P hP (by decide : 1 < 2)
    (by rw [hG]; decide) (q := 3) h46 hfree
  rw [hN] at hd
  exact (by decide : ¬ (22356 / 162) * 2 ∣ 23 ^ 2 * (2 : ℕ).factorial * (23 - 1)) hd

end Erdos1160.SeedFifteen
