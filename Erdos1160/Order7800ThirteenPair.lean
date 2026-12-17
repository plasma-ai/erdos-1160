module

public import Erdos1160.Order15600ThirteenMover
import all Erdos1160.Order15600ThirteenMover
import all Erdos1160.SimplePrimeGenerationRank
import Erdos1160.Order7800PermutationDegree

import Erdos1160.PrimePowerOneGeneratorCount

public section

open Subgroup Equiv Finset Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem prime_mover_7800 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 7800) (P : Sylow 13 G) :
    Nat.card P = 13 ∧ ∃ x : G, orderOf x = 2 ∧ x ∉ normalizer (P : Set G) ∧ P.toSubgroup ⊔ zpowers x = ⊤ := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : Nat.card P = 13 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 600) hG (by decide)).1
  let N := normalizer (P : Set G)
  have hproper : N ≠ ⊤ := by
    intro he
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
    · rw [show Nat.card P = Nat.card P.toSubgroup from rfl, h, card_bot] at hP
      contradiction
    · rw [show Nat.card P = Nat.card P.toSubgroup from rfl, h, card_top, hG] at hP
      contradiction
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ (by decide))
  obtain ⟨x, hx, hxN⟩ := prime_order_outside Nat.prime_two a ha N hproper
  refine ⟨hP, x, hx, hxN, ?_⟩
  let H := P.toSubgroup ⊔ zpowers x
  change H = ⊤
  by_contra he
  have hPH : P.toSubgroup ≤ H := le_sup_left
  have hxH : x ∈ H := (show zpowers x ≤ H from le_sup_right) (mem_zpowers x)
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => he (top_le_iff.mp (h ▸ H.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hc, index_bot, hG, H.index_eq_card_div, hG] at hf
  have hlt := (card_lt_of_lt (lt_top_iff_ne_top.mpr he)).trans_eq (card_top.trans hG)
  let Q := P.subtype hPH
  have hQ : Nat.card Q = 13 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have h13 : 13 ≤ 7800 / Nat.card H := by
    by_contra! he
    exact (by decide : ¬ 7800 ∣ Nat.factorial 12) (hf.trans (Nat.factorial_dvd_factorial (by omega)))
  have h13' := h13.trans (Nat.div_le_div_right (c := Nat.card H) (by decide : 7800 ≤ 15600))
  have hf' := (by decide : 15600 ∣ Nat.factorial 13).trans (Nat.factorial_dvd_factorial h13')
  have hh := proper_thirteen_normal_15600 H ((hG ▸ H.card_subgroup_dvd_card).trans (by decide : 7800 ∣ 15600)) (by omega) (hP ▸ card_dvd_of_le hPH)
    (hx ▸ H.orderOf_dvd_natCard hxH) hf' Q hQ
  exact hxN ((normal_subgroupOf_iff_le_normalizer hPH).mp hh hxH)


theorem simple_pair_le_7800 : gWith (fun G => IsSimpleGroup G) 7800 ≤ 90074500185897175 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hS (S : Sylow 13 (Perm (Fin 26))) : Nat.card S = 169 := by
    have hh : Nat.card (Perm (Fin 26)) = 13 ^ 2 * 2386340006666305536000000 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide +kernel
    exact (sylow_card_index_of_card_eq_prime_pow_mul S hh (by decide +kernel)).1
  have hm (S : Sylow 13 (Perm (Fin 26))) : Nat.card {T : Subgroup S // Nat.card T = 13} ≤ 169 := by
    apply (card_subgroups_of_order_le_sylow_product_shortened S 13).trans
    rw [hS]
    decide +kernel
  have hq : Nat.card {z : Perm (Fin 26) // orderOf z = 2} ≤ 532985208200575 := by
    have h := card_prime_order_permutations_le_type_sum (d := 26) Nat.prime_two
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_le_prime_power_marks_one_generator_of_exists (A := Perm (Fin 26)) (p := 13) (q := 2)
    (u := 13) (fun G => IsSimpleGroup G) (by decide) hm ?_ ?_).trans
  · exact (Nat.mul_le_mul_left _ hq).trans_eq (by decide +kernel)
  · intro G hG hi P
    obtain ⟨hp, t, ht, _, hg⟩ := @prime_mover_7800 G hi hG P
    exact ⟨hp, t, ht, hg⟩
  · intro G hG hi
    exact @exists_faithful_action_of_simple_order7800 G hi hG

end Erdos1160.SeedFourteen
