module

public import Erdos1160.Order15120Involution
public import Erdos1160.IndexPrimeTwoGeneratorCount
import Erdos1160.SylowMarkedTwoGenerators
import all Erdos1160.Order1980Simple

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Order15120

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem small_action_of_five_hundred_forty_sevens (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 15120) (hc : Nat.card (Sylow 7 G) = 540) :
    ∃ f : G →* Perm (Fin 36), Function.Injective f := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 7 G := default
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2160) hG (by decide)
  have hN : Nat.card N = 28 := by
    have h := N.card_mul_index
    change Nat.card N * (normalizer (P : Set G)).index = Nat.card G at h
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hact : ∃ n : N, P.toSubgroup.normalizerMonoidHom n ≠ 1 := by
    by_contra! h
    apply noncentral_sylow_normalizer_of_simple P (by rw [hP]; decide) (by rw [hi]; decide)
    intro a ha
    have hk : (⟨a, ha⟩ : N) ∈ P.toSubgroup.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr (h _)
    rw [Subgroup.normalizerMonoidHom_ker] at hk
    exact hk
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : Finite (MulAut P) := Finite.of_injective (fun e : MulAut P => (e : P → P))
    DFunLike.coe_injective
  let f := (P : Subgroup G).normalizerMonoidHom
  have hA : Nat.card (MulAut P) = 6 := by
    rw [IsCyclic.card_mulAut, hP]
    decide
  have hFd : Nat.card f.range ∣ 2 :=
    Nat.dvd_gcd (hA ▸ f.range.card_subgroup_dvd_card) (hN ▸ Subgroup.card_range_dvd f)
  have hF : Nat.card f.range = 2 := by
    refine ((Nat.dvd_prime Nat.prime_two).mp hFd).resolve_left ?_
    intro h
    let : Subsingleton f.range := Finite.card_le_one_iff_subsingleton.mp h.le
    obtain ⟨x, hx⟩ := hact
    apply hx
    exact congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict x) 1)
  have hker : Nat.card f.ker = 14 := by
    have h := Subgroup.card_ker_mul_card_range f
    change Nat.card f.ker * Nat.card f.range = Nat.card N at h
    rw [hF, hN] at h
    omega
  have hCN : C ≤ N := Subgroup.centralizer_le_normalizer _
  have hC : Nat.card C = 14 := by
    change Nat.card ((P : Subgroup G).normalizerMonoidHom.ker) = 14 at hker
    rw [Subgroup.normalizerMonoidHom_ker] at hker
    change Nat.card (C.subgroupOf N) = 14 at hker
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hCN).toEquiv] at hker
  have hPC : (P : Subgroup G) ≤ C := Subgroup.le_centralizer (H := (P : Subgroup G))
  let R := (P : Subgroup G).subgroupOf C
  have hR : Nat.card R = 7 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPC).toEquiv).trans hP
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := R) 7 (by rw [hR])
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 (by rw [hC]; decide)
  have htG : orderOf (t : G) = 2 := (Subgroup.orderOf_coe t).trans ht
  have hzC : orderOf (z : C) = 7 := (Subgroup.orderOf_coe z).trans hz
  have hzt : Commute (z : C) t := by
    change (z : C) * t = t * (z : C)
    apply Subtype.ext
    exact Subgroup.mem_centralizer_iff.mp t.property ((z : C) : G) z.property
  have hgen : orderOf ((z : C) * t) = Nat.card C := by
    rw [hzt.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hzC, ht]; decide), hzC, ht, hC]
  let : IsCyclic C := isCyclic_of_orderOf_eq_card _ hgen
  have hTcard : Nat.card {s : C // orderOf s = 2} = 1 := by
    let : Fintype C := Fintype.ofFinite C
    have htwo : 2 ∣ Fintype.card C := by rw [← Nat.card_eq_fintype_card, hC]; decide
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (IsCyclic.card_orderOf_eq_totient htwo).trans (by decide)
  let : Subsingleton {s : C // orderOf s = 2} :=
    Finite.card_le_one_iff_subsingleton.mp hTcard.le
  have hunique (s : C) (hs : orderOf s = 2) : s = t :=
    congrArg Subtype.val (Subsingleton.elim (⟨s, hs⟩ : {s : C // orderOf s = 2}) ⟨t, ht⟩)
  let H := Subgroup.centralizer ({(t : G)} : Set G)
  have hNH : N ≤ H := by
    intro x hx
    let xN : N := ⟨x, hx⟩
    let tN : N := ⟨t, hCN t.property⟩
    have htN : tN ∈ C.subgroupOf N := t.property
    have hCn : (C.subgroupOf N).Normal := inferInstance
    have hmem : xN * tN * xN⁻¹ ∈ C.subgroupOf N := hCn.conj_mem tN htN xN
    let s : C := ⟨x * (t : G) * x⁻¹, hmem⟩
    have hs : orderOf s = 2 := (Subgroup.orderOf_coe s).symm.trans
      (((MulAut.conj x).orderOf_eq (t : G)).trans htG)
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (hunique s hs))
  have hPH : (P : Subgroup G) ≤ H := Subgroup.le_normalizer.trans hNH
  let Q := P.subtype hPH
  have hQN : Nat.card (Subgroup.normalizer (Q : Set H)) = 28 := by
    change Nat.card (Subgroup.normalizer (((P : Subgroup G).subgroupOf H) : Set H)) = 28
    rw [← Subgroup.subgroupOf_normalizer_eq hPH]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNH).toEquiv).trans hN
  have hprod := (Subgroup.normalizer (Q : Set H)).card_mul_index
  rw [hQN, ← Q.card_eq_index_normalizer] at hprod
  have hcount : Nat.card (Sylow 7 H) ∣ 540 := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 28)).mp
    have hd := H.card_subgroup_dvd_card
    rw [hG] at hd
    change Nat.card H ∣ 28 * 540 at hd
    rwa [hprod]
  have hd := (by decide +kernel : ∀ i ∈ (540 : ℕ).divisors, i ≡ 1 [MOD 7] →
    i = 1 ∨ i = 15 ∨ i = 36 ∨ i = 540) _ (Nat.mem_divisors.mpr ⟨hcount, by decide⟩)
      (card_sylow_modEq_one 7 H)
  have hh : H ≠ ⊤ := by
    intro he
    have hz : (t : G) ∈ center G := by
      apply mem_center_iff.mpr
      intro a
      apply mem_centralizer_singleton_iff.mp
      exact (show a ∈ H from he ▸ mem_top _)
    let K := zpowers (t : G)
    let : K.Normal := normal_of_le_center (zpowers_le.mpr hz)
    have hk : Nat.card K = 2 := (Nat.card_zpowers _).trans htG
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with h | h
    · rw [h, card_bot] at hk
      contradiction
    · rw [h, card_top, hG] at hk
      contradiction
  have hidx : H.index ≤ 36 := by
    have hiH := H.card_mul_index.trans hG
    rcases hd with h | h | h | h <;> rw [h] at hprod
    · have hsmall : Nat.card H = 28 := by omega
      exact (no_involution_centralizer_twenty_eight hG _ htG hsmall).elim
    · have hsize : Nat.card H = 420 := by omega
      rw [hsize] at hiH
      omega
    · have hsize : Nat.card H = 1008 := by omega
      rw [hsize] at hiH
      omega
    · have hsize : Nat.card H = 15120 := by omega
      exact (hh (H.eq_top_of_card_eq (hsize.trans hG.symm))).elim
  obtain ⟨f, hf⟩ := exists_embedding_of_simple_subgroup_index H hh rfl
  exact exists_embedding_perm_of_le hidx ⟨f, hf⟩

end Erdos1160.Order15120
