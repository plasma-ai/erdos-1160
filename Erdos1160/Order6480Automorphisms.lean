module

public import Erdos1160.PrimeOrderGeneratorCensus
import all Erdos1160.SimplePrimeGenerationRank
import all Erdos1160.PrimeSylowNormalizerIncidence

/-! # An automorphism bound at order 6480 -/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.Order12960

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem five_generators (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6480)
    (x : G) (hx : orderOf x = 5) :
    ∃ T : Finset G, T.card ≤ 4 ∧ (∀ z ∈ T, orderOf z = 5) ∧ closure (T : Set G) = ⊤ := by
  classical
  let P (j b : ℕ) :=
    ∃ T : Finset G, T.card ≤ j ∧ x ∈ T ∧ (∀ z ∈ T, orderOf z = 5) ∧
      (closure (T : Set G) = ⊤ ∨ b ≤ Nat.card (closure (T : Set G)))
  have step {j b c : ℕ} (h : P j b)
      (ht : ∀ d ∈ (6480 : ℕ).divisors, 5 ∣ d → 5 * b ≤ d → c ≤ d) : P (j + 1) c := by
    obtain ⟨T, hT, hxT, horder, hg⟩ := h
    let H := closure (T : Set G)
    by_cases htop : H = ⊤
    · exact ⟨T, hT.trans (Nat.le_succ _), hxT, horder, Or.inl htop⟩
    obtain ⟨y, hy, hn⟩ := prime_order_outside Nat.prime_five x hx H htop
    let U := insert y T
    let K := closure (U : Set G)
    have hHK : H ≤ K := closure_mono (Finset.coe_subset.mpr (subset_insert _ _))
    have hyK : y ∈ K := subset_closure (mem_insert_self _ _)
    have hp : 5 ∣ Nat.card K := hy ▸ K.orderOf_dvd_natCard hyK
    have hcard := (Nat.mul_le_mul_right 5 (hg.resolve_left htop)).trans
      (card_mul_prime_le_of_adjoin Nat.prime_five hHK hy hn hyK)
    have hd : Nat.card K ∈ (6480 : ℕ).divisors :=
      Nat.mem_divisors.mpr ⟨hG ▸ K.card_subgroup_dvd_card, by decide⟩
    refine ⟨U, (card_insert_le _ _).trans (by omega), mem_insert_of_mem hxT, ?_, Or.inr ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hy
      · exact horder _ hz
    · exact ht _ hd hp (by simpa only [Nat.mul_comm 5 b] using hcard)
  have h1 : P 1 5 := by
    refine ⟨{x}, by simp, by simp, ?_, Or.inr ?_⟩
    · intro z hz
      simpa only [mem_singleton.mp hz] using hx
    · rw [coe_singleton, ← Subgroup.zpowers_eq_closure, Nat.card_zpowers, hx]
  have h2 : P 2 30 := step h1 (by decide +kernel)
  have h3 : P 3 180 := step h2 (by decide +kernel)
  obtain ⟨T, hT, hxT, ho, hs⟩ : P 4 900 := step h3 (by decide +kernel)
  refine ⟨T, hT, ho, ?_⟩
  by_contra ht
  let H := closure (T : Set G)
  have hp : 5 ∣ Nat.card H := hx ▸ H.orderOf_dvd_natCard (subset_closure hxT)
  have hlt : Nat.card H < 6480 :=
    (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr ht)).trans_eq (card_top.trans hG)
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => ht (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hfac := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hcore, index_bot, hG, H.index_eq_card_div, hG] at hfac
  have htest : ∀ d ∈ (6480 : ℕ).divisors, 5 ∣ d → 900 ≤ d → d < 6480 →
      ¬6480 ∣ (6480 / d).factorial := by decide +kernel
  exact htest _ (Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card, by decide⟩)
    hp (hs.resolve_left ht) hlt hfac

theorem card_automorphisms_of_simple_order6480 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 6480) (hns : ¬ Group.IsSolvable G) :
    Nat.card (MulAut G) ≤ 557256278016 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have he := exists_prime_orderOf_dvd_card' (G := G) 5 (hG ▸ (by decide : 5 ∣ 6480))
  obtain ⟨x, hx⟩ := he
  obtain ⟨T, hT, ho, ht⟩ := five_generators G hG x hx
  have hP (P : Sylow 5 G) : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1296) hG (by decide)).1
  let P : Sylow 5 G := default
  have h := actual_incidence_conditions 5 (by decide : 2 < 6480) hG
    (by decide : 6480 = 5 * 1296) (by decide) hns P
  have htest : ∀ d ∈ (1296 : ℕ).divisors, primeSylowIncidenceConditions 5 6480 5 d → d ≤ 216 := by
    decide +kernel
  have hcount := htest _ h.2.2.1 h.2.2.2
  exact (card_mulAut_le_prime_order_generator_choices T hT ho ht ⟨x, hx⟩).trans
    (Nat.pow_le_pow_left ((card_prime_order_elements_le_sylow_mul hP).trans
      (Nat.mul_le_mul_right _ hcount)) 4)

end Erdos1160.Order12960
