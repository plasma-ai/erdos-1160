module

public import Erdos1160.Order5040SevenSylow
import all Erdos1160.Order3960RadicalQuotients

/-! # Maximality and the Sylow action in degree thirty-six -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order5040

local instance order5040ThirtySixPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem seven_maximal_of_thirty_six {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 5040)
    (hr : Nat.card (Sylow 7 G) = 36) (P : Sylow 7 G) : IsCoatom (normalizer (P : Set G)) := by
  let N := normalizer (P : Set G)
  have hh := N.card_mul_index
  rw [← P.card_eq_index_normalizer, hr, hG] at hh
  have hN : Nat.card N = 140 := by omega
  change IsCoatom N
  refine ⟨fun h => (by rw [h, card_top, hG] at hN; contradiction), ?_⟩
  intro M hlt
  by_contra hproper
  have hNM : N ≤ M := hlt.le
  have hPM := P.le_normalizer.trans hNM
  let R := P.subtype hPM
  have hRN : normalizer (R : Set M) = N.subgroupOf M := (subgroupOf_normalizer_eq hPM).symm
  have hNc : Nat.card (normalizer (R : Set M)) = 140 := by
    rw [hRN, Nat.card_congr (subgroupOfEquivOfLe hNM).toEquiv, hN]
  have hprod := (normalizer (R : Set M)).card_mul_index
  rw [hNc, ← R.card_eq_index_normalizer] at hprod
  have hMprod := M.card_mul_index
  rw [hG, ← hprod, Nat.mul_assoc] at hMprod
  have hdi : Nat.card (Sylow 7 M) * M.index = 36 := by omega
  have hgt := card_lt_of_lt hlt
  rw [hN, ← hprod] at hgt
  have hi := one_lt_index_of_ne_top hproper
  have hc : ∀ r ∈ (36 : ℕ).divisors, r ≡ 1 [MOD 7] → r = 1 ∨ r = 36 := by decide +kernel
  rcases hc _ (Nat.mem_divisors.mpr ⟨⟨_, hdi.symm⟩, by decide⟩) (card_sylow_modEq_one 7 M) with h | h
  · omega
  · rw [h] at hdi; omega

theorem normalized_thirty_six {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hr : Nat.card (Sylow 7 G) = 36) (P : Sylow 7 G) (hp : Nat.card P = 7)
    (v : Perm (Fin 36)) (hv : v.cycleType = Multiset.replicate 5 7) :
    ∃ f : G →* Perm (Fin 36), Function.Injective f ∧ P.toSubgroup.map f = zpowers v := by
  classical
  let X := Sylow 7 G
  let : Fintype X := Fintype.ofFinite _
  let e : X ≃ Fin 36 := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hr)
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G X)
  have hf : Function.Injective f := e.permCongrHom.injective.comp
    (injective_sylow_action_of_simple (by rw [hr]; decide))
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hp])
  let z : G := a
  have hz : orderOf z = 7 := (Subgroup.orderOf_coe a).trans ha
  have hzp : zpowers z = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr a.property)
    (by rw [Nat.card_zpowers, hz, hp])
  have hfix : Function.fixedPoints (f z) = {e P} := by
    ext i
    change f z i = i ↔ i = e P
    let Q := e.symm i
    have he : f z i = e (z • Q) := rfl
    constructor
    · intro hi
      have hq : z • Q = Q := e.injective (by rw [← he, hi]; exact (e.apply_symm_apply i).symm)
      have hle : P.toSubgroup ≤ normalizer (Q : Set G) := by
        rw [← hzp]; exact zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp hq)
      have hh := P.isPGroup'.inf_normalizer_sylow Q
      rw [inf_of_le_left hle] at hh
      have heq : Q = P := Sylow.ext (P.is_maximal' Q.isPGroup' (hh.le.trans inf_le_right))
      exact (e.apply_symm_apply i).symm.trans (congrArg e heq)
    · rintro rfl
      change e (z • e.symm (e P)) = e P
      rw [e.symm_apply_apply, Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer a.property)]
  have hord : orderOf (f z) = 7 := (orderOf_injective f hf z).trans hz
  have ht := Perm.cycleType_of_pow_prime_eq_one (hord ▸ pow_orderOf_eq_one (f z))
  have hzero : Fintype.card (Function.fixedPoints (f z)) = 1 := by
    rw [← Nat.card_eq_fintype_card, hfix]; simp
  rw [Perm.card_fixedPoints, Fintype.card_fin] at hzero
  have hle := (f z).sum_cycleType_le
  rw [Fintype.card_fin] at hle
  have hm : (f z).cycleType.sum = 35 := by omega
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul] at hm
  have hs : (f z).cycleType.card = 5 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 7) hm
  obtain ⟨b, hb⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq ((hs ▸ ht).trans hv.symm))
  let F := (MulAut.conj b).toMonoidHom.comp f
  exact ⟨F, (MulAut.conj b).injective.comp hf, by
    rw [← hzp, MonoidHom.map_zpowers]; change zpowers (b * f z * b⁻¹) = _; rw [hb]⟩

end Erdos1160.Order5040
