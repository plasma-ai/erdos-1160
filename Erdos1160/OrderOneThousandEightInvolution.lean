module

public import Erdos1160.NormalPrime

import Erdos1160.SylowCore
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The involution centralizing a Sylow seven subgroup at order 1008

A nontrivial normalizer action gives a cyclic centralizer of order fourteen.
Its unique involution is centralized by the normalizer.
-/

@[expose] public section

namespace Erdos1160

/-- With thirty-six Sylow seven subgroups and a nontrivial normalizer action,
the associated involution is central or its centralizer is that normalizer. -/
theorem involution_centralizer_cases_of_order_one_thousand_eight
    (G : FiniteGrp.{0}) (hG : Nat.card G = 1008) (P : Sylow 7 G)
    (hc : Nat.card (Sylow 7 G) = 36)
    (hact : ∃ n : Subgroup.normalizer (P : Set G), (P : Subgroup G).normalizerMonoidHom n ≠ 1) :
    ∃ t : G, orderOf t = 2 ∧ t ∈ Subgroup.centralizer (P : Set G) ∧
      Nat.card (Subgroup.centralizer (P : Set G)) = 14 ∧
      (∀ s ∈ Subgroup.centralizer (P : Set G), orderOf s = 2 → s = t) ∧
      (Subgroup.centralizer ({t} : Set G) = Subgroup.normalizer (P : Set G) ∨
        HasNormalPrime 2 G) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := Subgroup.normalizer (P : Set G)
  let C := Subgroup.centralizer (P : Set G)
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)).1
  have hN : Nat.card N = 28 := by
    have h := N.card_mul_index
    change Nat.card N * (Subgroup.normalizer (P : Set G)).index = Nat.card G at h
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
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
  refine ⟨t, htG, t.property, hC, ?_, ?_⟩
  · intro s hs ho
    let sC : C := ⟨s, hs⟩
    exact congrArg Subtype.val (hunique sC ((Subgroup.orderOf_coe sC).symm.trans ho))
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
  have hcount : Nat.card (Sylow 7 H) ∣ 36 := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 28)).mp
    have hd := H.card_subgroup_dvd_card
    rw [hG] at hd
    change Nat.card H ∣ 28 * 36 at hd
    rwa [hprod]
  have hcases : Nat.card (Sylow 7 H) = 1 ∨ Nat.card (Sylow 7 H) = 36 := by
    have h : ∀ d : Fin 37, (d : ℕ) ∣ 36 → (d : ℕ) ≡ 1 [MOD 7] →
        (d : ℕ) = 1 ∨ (d : ℕ) = 36 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hcount)⟩
      hcount (card_sylow_modEq_one 7 H)
  rcases hcases with h | h
  · left
    have hH : Nat.card H = 28 := by rw [h] at hprod; omega
    exact (Subgroup.eq_of_le_of_card_ge hNH (hH.trans hN.symm).le).symm
  · right
    have hH : Nat.card H = Nat.card G := by rw [h] at hprod; rw [hG]; omega
    have htop : H = ⊤ := H.eq_top_of_card_eq hH
    have htZ : (t : G) ∈ Subgroup.center G := by
      apply Subgroup.mem_center_iff.mpr
      intro x
      apply Subgroup.mem_centralizer_singleton_iff.mp
      change x ∈ H
      rw [htop]
      exact Subgroup.mem_top x
    exact ⟨Subgroup.zpowers (t : G), Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr htZ),
      (Nat.card_zpowers (t : G)).trans htG⟩

end Erdos1160

/--
info: 'Erdos1160.involution_centralizer_cases_of_order_one_thousand_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.involution_centralizer_cases_of_order_one_thousand_eight
