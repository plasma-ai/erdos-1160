module

public import Erdos1160.CrossSylowNormalizerAction
public import Erdos1160.LinkedSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SylowCore

public section

open Subgroup

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem simple_zero_31360 : gWith (fun G => IsSimpleGroup G) 31360 = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) 31360).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ 31360)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G,⟨hG,hi⟩,rfl⟩
  let : IsSimpleGroup G := hi
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hp : Nat.Prime 31360 := hG ▸ IsSimpleGroup.prime_card
    rcases (Nat.dvd_prime hp).mp (by decide : 2 ∣ 31360) with h | h <;> omega
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let Q : Sylow 7 G := default
  obtain ⟨_,hq⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 640) hG (by decide)
  obtain ⟨hs,hgt,hm,hf⟩ := cross_sylow_count Q (by rw [hG]; decide) hns hq
  have test7 : ∀ r ∈ (640 : ℕ).divisors, 1 < r → r ≡ 1 [MOD 7] →
      (32 < r ∨ 31360 ∣ r.factorial) → r = 64 := by decide +kernel
  have h64 := test7 _ hs hgt hm (Or.inr (hG ▸ hf))
  let M := normalizer (Q : Set G)
  have hM : Nat.card M = 490 := by
    have hh := (normalizer (Q : Set G)).card_mul_index
    rw [← Q.card_eq_index_normalizer,h64,hG] at hh
    change Nat.card (normalizer (Q : Set G)) = 490
    omega
  have hP (P : Sylow 5 G) := actual_incidence_conditions 3 (by decide : 2 < 31360) hG
    (by decide : 31360 = 5 * 6272) (by decide) hns P
  obtain ⟨c,hc,hcm,P,hd⟩ := exists_normalizer_incidence_divisor M (fun P => (hP P).1)
    (by rw [hM]; decide)
  rw [hM] at hc hd
  have testC : ∀ c ∈ ((490 : ℕ) / 5).divisors, c ≡ 1 [MOD 5] → c = 1 := by decide +kernel
  rw [testC _ hc hcm,Nat.div_one,(hP P).2.1] at hd
  have test5 : ∀ r ∈ (6272 : ℕ).divisors, primeSylowIncidenceConditions 3 31360 5 r →
      ¬ 490 ∣ 31360 / r := by decide +kernel
  exact test5 _ (hP P).2.2.1 (hP P).2.2.2 hd

end Erdos1160.SeedFifteen
