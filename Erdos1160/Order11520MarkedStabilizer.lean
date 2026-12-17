module

public import Erdos1160.Order11520NonsolvableCount
import all Erdos1160.Order11520NonsolvableCount
import all Erdos1160.SimplePrimeGenerationRank

/-! # Maximal subgroups containing a Sylow five normalizer at order 11520 -/

@[expose] public section

open Subgroup Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem exists_order11520_marked_stabilizer (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hg : Nat.card G = 11520) (hn : ¬ Group.IsSolvable G) (P : Sylow 5 G) :
    ∃ H : Subgroup G, IsCoatom H ∧ normalizer (P : Set G) ≤ H ∧
      Nat.card H ∈ ({20,120,320,720} : Finset ℕ) ∧
      ∃ t : G, orderOf t = 2 ∧ H ⊔ zpowers t = ⊤ := by
  classical
  let N := normalizer (P : Set G)
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn5 := simple_order11520_sylow_fives G hg hn
  have hN : Nat.card N = 20 ∨ Nat.card N = 120 := by
    have hmul := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hg] at hmul
    rcases hn5 with h | h <;> rw [h] at hmul <;> omega
  have hproper : N ≠ ⊤ := by
    intro he
    rw [he, card_top, hg] at hN
    omega
  obtain ⟨H, hH, hNH⟩ := (eq_top_or_exists_le_coatom N).resolve_left hproper
  let R := P.subtype (P.le_normalizer.trans hNH)
  have hnR : normalizer (R : Set H) = N.subgroupOf H := (subgroupOf_normalizer_eq (P.le_normalizer.trans hNH)).symm
  have hc : Nat.card (normalizer (R : Set H)) = Nat.card N := by
    rw [hnR]
    exact Nat.card_congr (subgroupOfEquivOfLe hNH).toEquiv
  have hR := (normalizer (R : Set H)).card_mul_index
  rw [← R.card_eq_index_normalizer,hc] at hR
  have hdiv : Nat.card H ∣ 11520 := hg ▸ H.card_subgroup_dvd_card
  have hidx : 11520 ∣ H.index.factorial := by
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
      (fun ht => hH.1 (top_le_iff.mp (ht ▸ H.normalCore_le)))
    have hf := card_core_quotient_dvd_factorial H
    rwa [← Subgroup.index_eq_card, hcore, Subgroup.index_bot, hg] at hf
  have hmin : 9 < H.index := by
    by_contra! he
    exact (by decide : ¬ 11520 ∣ Nat.factorial 9) (hidx.trans (Nat.factorial_dvd_factorial he))
  have hmul := H.card_mul_index
  rw [hg] at hmul
  have small := (Nat.mul_le_mul_left (Nat.card H) hmin)
  rw [hmul] at small
  have test : ∀ d ∈ socleFactoredDivisors 11520, d * 10 ≤ 11520 →
      ∀ m ∈ ({20,120} : Finset ℕ), m ∣ d → d / m ≡ 1 [MOD 5] → d ∈ ({20,120,320,720} : Finset ℕ) := by decide +kernel
  have hn0 : Nat.card N ≠ 0 := Nat.card_pos.ne'
  have hq : Nat.card H / Nat.card N = Nat.card (Sylow 5 H) := by
    rw [← hR, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn0)]
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hg]; decide)
  obtain ⟨t, ht, hout⟩ := prime_order_outside Nat.prime_two w hw H hH.1
  apply Exists.intro H
  refine ⟨hH, hNH, test _ (socleFactoredDivisors_eq 11520 ▸ Nat.mem_divisors.mpr ⟨hdiv,by decide⟩)
    small _ (by rcases hN with h | h <;> rw [h] <;> decide) (card_dvd_of_le hNH)
    (hq ▸ card_sylow_modEq_one 5 H), t, ht, hH.2 _ (lt_of_le_of_ne le_sup_left ?_)⟩
  intro he
  exact hout (he ▸ (show t ∈ H ⊔ zpowers t from (show zpowers t ≤ H ⊔ zpowers t from le_sup_right) (mem_zpowers _)))

end Erdos1160.SeedFourteen
