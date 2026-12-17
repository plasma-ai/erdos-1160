module

public import Mathlib.GroupTheory.Sylow

import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The central involution in the Sylow five normalizer at order 1040
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- An order-40 Sylow five normalizer cannot centralize the unique involution
in its order-20 centralizing subgroup when each normalizer element outside
that subgroup is an involution. -/
theorem order1040_false_of_unique_centralizing_involution {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 1040) (Q : Sylow 5 G)
    (hH : Nat.card (normalizer (Q : Set G)) = 40)
    (hD : Nat.card (centralizer (Q : Set G)) = 20) {y : G} (hy : orderOf y = 2)
    (huniq : ∀ x ∈ centralizer (Q : Set G), orderOf x = 2 → x = y)
    (hC : centralizer ({y} : Set G) = normalizer (Q : Set G))
    (houtside : ∀ x ∈ normalizer (Q : Set G), x ∉ centralizer (Q : Set G) → orderOf x = 2) :
    False := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H := normalizer (Q : Set G)
  let D := centralizer (Q : Set G)
  let T : Sylow 2 D := default
  have hT : Nat.card T = 4 := by rw [T.card_eq_multiplicity, hD]; decide +kernel
  let T₀ := (T : Subgroup D).map D.subtype
  have hT₀ : Nat.card T₀ = 4 := (card_map_of_injective D.subtype_injective).trans hT
  have hTD : T₀ ≤ D := map_subtype_le _
  have hTH : T₀ ≤ H := hTD.trans (centralizer_le_normalizer _)
  have hex : ∃ k ∈ T₀, orderOf k = 4 := by
    by_contra! hn
    have hle : T₀ ≤ zpowers y := by
      intro k hk
      have hd : orderOf k ∣ 4 := hT₀ ▸ T₀.orderOf_dvd_natCard hk
      have htest : ∀ n : Fin 5, n.val ∣ 4 → n.val = 1 ∨ n.val = 2 ∨ n.val = 4 := by
        decide +kernel
      rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd with h | h | h
      · rw [orderOf_eq_one_iff.mp h]
        exact (zpowers y).one_mem
      · rw [huniq k (hTD hk) h]
        exact mem_zpowers y
      · exact (hn k hk h).elim
    have hd := card_dvd_of_le hle
    rw [hT₀, Nat.card_zpowers, hy] at hd
    exact (by decide : ¬ 4 ∣ 2) hd
  obtain ⟨k, hk, hkord⟩ := hex
  have hksq : k ^ 2 ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hkord] at hd
    exact (by decide : ¬ 4 ∣ 2) hd
  have hk₂ : orderOf (k ^ 2) = 2 := by
    rw [orderOf_pow, hkord]
    decide +kernel
  have hky : k ^ 2 = y := huniq _ (D.pow_mem (hTD hk) 2) hk₂
  let T₁ := T₀.subgroupOf H
  have hT₁ : Nat.card T₁ = 4 :=
    (Nat.card_congr (subgroupOfEquivOfLe hTH).toEquiv).trans hT₀
  have hT₁p : IsPGroup 2 T₁ := IsPGroup.of_card (n := 2) hT₁
  obtain ⟨S, hTS⟩ := hT₁p.exists_le_sylow
  let S₀ := (S : Subgroup H).map H.subtype
  have hSH : S₀ ≤ H := map_subtype_le _
  have hTS₀ : T₀ ≤ S₀ := by
    rw [← map_subgroupOf_eq_of_le hTH]
    exact map_mono hTS
  have hkS : k ∈ S₀ := hTS₀ hk
  have hyS : y ∈ S₀ := hky ▸ S₀.pow_mem hkS 2
  have huniqueS (x : G) (hxS : x ∈ S₀) (hx₂ : orderOf x = 2)
      (hcentral : ∀ a ∈ S₀, Commute x a) : x = y := by
    by_cases hxD : x ∈ D
    · exact huniq x hxD hx₂
    have hxkD : x * k ∉ D := by
      intro hxk
      exact hxD (by simpa only [mul_inv_cancel_right] using D.mul_mem hxk (D.inv_mem (hTD hk)))
    have hxk₂ := houtside (x * k) (hSH (S₀.mul_mem hxS hkS)) hxkD
    have hpow : (x * k) ^ 2 = 1 := hxk₂ ▸ pow_orderOf_eq_one (x * k)
    have hxpow : x ^ 2 = 1 := hx₂ ▸ pow_orderOf_eq_one x
    rw [(hcentral k hkS).mul_pow 2, hxpow, one_mul] at hpow
    exact (hksq hpow).elim
  have hS : Nat.card S = 8 := by rw [S.card_eq_multiplicity, hH]; decide +kernel
  have hS₀ : Nat.card S₀ = 8 := (card_map_of_injective H.subtype_injective).trans hS
  obtain ⟨P, hSP⟩ := (S.isPGroup'.map H.subtype).exists_le_sylow
  have hP : Nat.card P = 16 := by rw [P.card_eq_multiplicity, hG]; decide +kernel
  let U := S₀.subgroupOf (P : Subgroup G)
  have hU : Nat.card U = 8 := (Nat.card_congr (subgroupOfEquivOfLe hSP).toEquiv).trans hS₀
  have huindex : U.index = 2 := by
    rw [U.index_eq_card_div, hP, hU]
  let : U.Normal := normal_of_index_eq_two huindex
  let Z := (center U).map U.subtype
  let : Z.Normal := inferInstanceAs (((center U).map U.subtype).Normal)
  let yU : U := ⟨⟨y, hSP hyS⟩, hyS⟩
  have hyc : yU ∈ center U := by
    apply mem_center_iff.mpr
    intro a
    apply Subtype.ext
    apply Subtype.ext
    have ha : ((a : P) : G) ∈ normalizer (Q : Set G) := hSH a.property
    rw [← hC] at ha
    exact mem_centralizer_singleton_iff.mp ha
  have hPcent : (P : Subgroup G) ≤ centralizer ({y} : Set G) := by
    intro x hx
    let p : P := ⟨x, hx⟩
    have hyZ : (yU : P) ∈ Z := ⟨yU, hyc, rfl⟩
    have hpz : p * (yU : P) * p⁻¹ ∈ Z := (inferInstance : Z.Normal).conj_mem _ hyZ p
    change p * (yU : P) * p⁻¹ ∈ (center U).map U.subtype at hpz
    obtain ⟨z, hz, hzp⟩ := mem_map.mp hpz
    have hzG : ((z : P) : G) = x * y * x⁻¹ := congrArg Subtype.val hzp
    have hzo : orderOf ((z : P) : G) = 2 := by
      rw [hzG]
      exact ((MulAut.conj x).orderOf_eq y).trans hy
    have hzcentral (a : G) (ha : a ∈ S₀) : Commute ((z : P) : G) a := by
      let aU : U := ⟨⟨a, hSP ha⟩, ha⟩
      exact congrArg (fun w : U => ((w : P) : G)) (mem_center_iff.mp hz aU).symm
    have hzy := huniqueS _ z.property hzo hzcentral
    exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp (hzG.symm.trans hzy))
  have hd := card_dvd_of_le hPcent
  rw [hP, hC, hH] at hd
  exact (by decide : ¬ 16 ∣ 40) hd

end Erdos1160

/-- info: 'Erdos1160.order1040_false_of_unique_centralizing_involution' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1040_false_of_unique_centralizing_involution
