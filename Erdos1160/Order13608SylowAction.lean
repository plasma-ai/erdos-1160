module

public import Erdos1160.Order4536NormalizerMarks
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.Order4032InvolutionMovers

/-! # The degree-28 action and maximal Sylow-seven normalizers at order 13608 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order13608

local instance order13608ActionPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance order13608ActionPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

private theorem three_card (hG : Nat.card G = 13608) :
    Nat.card (Sylow 3 G) = 28 := by
  classical
  let P : Sylow 3 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 56) hG (by decide)
  let r := Nat.card (Sylow 3 G)
  have hd : r ∣ 56 := hi ▸ P.card_dvd_index
  have hne : normalizer (P : Set G) ≠ ⊤ := by
    intro ht
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | hb
    · rw [hb, card_bot] at hP; contradiction
    · rw [hb, card_top, hG] at hP; contradiction
  have hr : 1 < r := by rw [show r = _ from P.card_eq_index_normalizer]; exact one_lt_index_of_ne_top hne
  let f := MulAction.toPermHom G (Sylow 3 G)
  have hf : Function.Injective f := injective_sylow_action_of_simple hr
  let : Fintype (Sylow 3 G) := Fintype.ofFinite _
  have hfac : 13608 ∣ r.factorial := by
    simpa only [r, ← hG, Nat.card_eq_fintype_card, Fintype.card_perm] using
      Subgroup.card_dvd_of_injective f hf
  have ht : ∀ d ∈ (56 : ℕ).divisors, 1 < d → d ≡ 1 [MOD 3] → 13608 ∣ d.factorial →
      d = 28 := by decide +kernel
  exact ht _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hr (card_sylow_modEq_one 3 G) hfac

theorem normalized_action (hG : Nat.card G = 13608) (P : Sylow 7 G)
    (v : Perm (Fin 28)) (hv : v.cycleType = Multiset.replicate 4 7) :
    ∃ f : G →* Perm (Fin 28), Function.Injective f ∧ P.toSubgroup.map f = zpowers v := by
  classical
  let X := Sylow 3 G
  let : Fintype X := Fintype.ofFinite _
  have hr := three_card hG
  let e : X ≃ Fin 28 := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hr)
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G X)
  have hf : Function.Injective f := e.permCongrHom.injective.comp
    (injective_sylow_action_of_simple (by rw [hr]; decide))
  have hp : Nat.card P = 7 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1944) hG (by decide)).1
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hp])
  let z : G := a
  have hz : orderOf z = 7 := (Subgroup.orderOf_coe a).trans ha
  have hzp : zpowers z = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr a.property)
    (by rw [Nat.card_zpowers, hz, hp])
  have hfix : Function.fixedPoints (f z) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    let Q := e.symm i
    have he : z • Q = Q := by
      apply e.injective
      change f z i = e (e.symm i)
      rw [e.apply_symm_apply]; exact hi
    let L := normalizer (Q : Set G)
    have hzL : z ∈ L := Sylow.smul_eq_iff_mem_normalizer.mp he
    have hL := L.card_mul_index
    rw [← Q.card_eq_index_normalizer, hr, hG] at hL
    have hd := orderOf_dvd_natCard (⟨z, hzL⟩ : L)
    rw [← Subgroup.orderOf_coe, hz, show Nat.card L = 486 by omega] at hd
    exact (by decide : ¬ 7 ∣ 486) hd
  have hord : orderOf (f z) = 7 := (orderOf_injective f hf z).trans hz
  have ht := Perm.cycleType_of_pow_prime_eq_one (hord ▸ pow_orderOf_eq_one (f z))
  have hzero : Fintype.card (Function.fixedPoints (f z)) = 0 := by
    rw [← Nat.card_eq_fintype_card, hfix]; simp
  rw [Perm.card_fixedPoints, Fintype.card_fin] at hzero
  have hle := (f z).sum_cycleType_le
  rw [Fintype.card_fin] at hle
  have hm : (f z).cycleType.sum = 28 := by omega
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul] at hm
  have hs : (f z).cycleType.card = 4 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 7) hm
  obtain ⟨b, hb⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq ((hs ▸ ht).trans hv.symm))
  let F := (MulAut.conj b).toMonoidHom.comp f
  exact ⟨F, (MulAut.conj b).injective.comp hf, by
    rw [← hzp, MonoidHom.map_zpowers]; change zpowers (b * f z * b⁻¹) = _; rw [hb]⟩

theorem seven_structure (hG : Nat.card G = 13608) (hns : ¬ Group.IsSolvable G) (P : Sylow 7 G) :
    Nat.card P = 7 ∧ Nat.card (normalizer (P : Set G)) = 84 ∧
    IsCoatom (normalizer (P : Set G)) := by
  obtain ⟨hp, hn, hd, htest⟩ := actual_incidence_conditions (a := 1944) 2 (by decide : 2 < 13608)
    hG (by decide) (by decide) hns P
  have test : ∀ r ∈ (1944 : ℕ).divisors, primeSylowIncidenceConditions 2 13608 7 r →
      r = 36 ∨ r = 162 := by decide +kernel
  have hr := test _ hd htest
  let N := normalizer (P : Set G)
  have hc : Nat.card N = 84 := by
    rcases hr with h | h
    · obtain ⟨v,hv⟩ := (Perm.exists_with_cycleType_iff (Fin 28) (m := Multiset.replicate 4 7)).mpr (by decide)
      obtain ⟨f,hf,hP⟩ := normalized_action hG P v hv
      have hle := Subgroup.le_normalizer_map (H := P.toSubgroup) f
      rw [hP] at hle
      have hdvd := (card_dvd_of_le hle).trans (Order4536.normalizer_card_dvd v hv)
      rw [card_map_of_injective hf] at hdvd
      change Nat.card (normalizer (P : Set G)) ∣ 345744 at hdvd
      rw [hn,h] at hdvd
      exact ((by decide : ¬ 13608 / 36 ∣ 345744) hdvd).elim
    · simpa only [h] using hn
  refine ⟨hp, hc, ?_⟩
  change IsCoatom N
  refine ⟨?_, ?_⟩
  · intro h
    rw [h, card_top, hG] at hc; omega
  intro M hlt
  by_contra hproper
  have hNM : N ≤ M := hlt.le
  have hPM := P.le_normalizer.trans hNM
  let R := P.subtype hPM
  have hRN : normalizer (R : Set M) = N.subgroupOf M := (subgroupOf_normalizer_eq hPM).symm
  have hNc : Nat.card (normalizer (R : Set M)) = Nat.card N := by
    rw [hRN, Nat.card_congr (subgroupOfEquivOfLe hNM).toEquiv]
  have hprod := (normalizer (R : Set M)).card_mul_index
  rw [hNc, ← R.card_eq_index_normalizer] at hprod
  have hMprod := M.card_mul_index
  rw [hG, ← hprod, Nat.mul_assoc] at hMprod
  have hgt := card_lt_of_lt hlt
  rw [← hprod] at hgt
  have hi := one_lt_index_of_ne_top hproper
  have hmod := card_sylow_modEq_one 7 M
  rw [hc] at hMprod hgt
  have he : Nat.card (Sylow 7 M) * M.index = 162 := by omega
  have ht : ∀ d ∈ (162 : ℕ).divisors, d ≡ 1 [MOD 7] → d = 1 ∨ d = 162 := by decide
  rcases ht _ (Nat.mem_divisors.mpr ⟨⟨_, he.symm⟩, by decide⟩) hmod with h | h <;> rw [h] at he hgt <;> omega

end Erdos1160.Order13608
