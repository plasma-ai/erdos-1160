module

public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Sylow

import Mathlib.Tactic

/-! # The prime-to-p part of the centralizer of a prime Sylow group -/

@[expose] public section

open Subgroup
open scoped IsMulCommutative

namespace Erdos1160.CharacterRows

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

/-- In the centralizer of the Sylow subgroup, the elements of order prime
to `p` form a complement preserved by the whole normalizer. -/
theorem prime_centralizer_complement (P : Subgroup G) (hP : Nat.card P = p)
    (hindex : ¬ p ∣ P.index) :
    ∃ K : Subgroup G, K ≤ centralizer (P : Set G) ∧
      Nat.card (centralizer (P : Set G)) = p * Nat.card K ∧
      ¬ p ∣ Nat.card K ∧ ∀ g ∈ normalizer (P : Set G), ∀ k ∈ K, g * k * g⁻¹ ∈ K := by
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsMulCommutative P := (inferInstance : IsCyclic P).isMulCommutative
  let C := centralizer (P : Set G)
  have hPC : P ≤ C := by
    intro a ha
    exact mem_centralizer_iff.mpr (fun b hb =>
      congrArg Subtype.val (mul_comm (⟨b, hb⟩ : P) ⟨a, ha⟩))
  let A := P.subgroupOf C
  have hA : Nat.card A = p := (Nat.card_congr (subgroupOfEquivOfLe hPC).toEquiv).trans hP
  have hcent : A ≤ center C := by
    intro a ha
    exact mem_center_iff.mpr (fun b => Subtype.ext
      ((mem_centralizer_iff.mp b.property) a.val ha).symm)
  let : A.Normal := normal_of_le_center hcent
  have hcop : (Nat.card A).Coprime A.index := by
    rw [hA]
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    intro hd
    apply hindex
    have hprod : A.index * C.index = P.index := relIndex_mul_index hPC
    exact hd.trans (hprod ▸ dvd_mul_right _ _)
  obtain ⟨H, hH⟩ := exists_right_complement'_of_coprime hcop
  let K := H.map C.subtype
  have hK : Nat.card K = Nat.card H := card_map_of_injective C.subtype_injective
  have hc : (Nat.card A).Coprime (Nat.card H) := hH.symm.index_eq_card ▸ hcop
  have hchar (y : C) (hy : y ^ Nat.card H = 1) : y ∈ H := by
    obtain ⟨⟨a, b⟩, rfl⟩ := ((isComplement_iff_bijective A H).mp hH).2 y
    have hab : Commute (a : C) (b : C) := (mem_center_iff.mp (hcent a.property) b.val).symm
    have hb := orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard b.property)
    rw [hab.mul_pow, hb, mul_one] at hy
    have hd : orderOf (a : C) ∣ Nat.card A := A.orderOf_dvd_natCard a.property
    have he := orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes hc hd (orderOf_dvd_of_pow_eq_one hy))
    change (a : C) * (b : C) ∈ H
    rw [he, one_mul]
    exact b.property
  have hN := (Subgroup.normal_subgroupOf_iff (centralizer_le_normalizer (P : Set G))).mp
    (inferInstance : (C.subgroupOf (normalizer (P : Set G))).Normal)
  refine ⟨K, fun _ ⟨x, _, hx⟩ => hx ▸ x.property, ?_, ?_, ?_⟩
  · rw [hK, ← hA]
    exact hH.card_mul_card.symm
  · rw [hK, ← (Fact.out : p.Prime).coprime_iff_not_dvd, ← hA]
    exact hc
  · rintro g hg _ ⟨k, hk, rfl⟩
    let y : C := ⟨g * k.val * g⁻¹, hN k.val g k.property hg⟩
    refine ⟨y, hchar y ?_, rfl⟩
    apply Subtype.ext
    change (MulAut.conj g k.val) ^ Nat.card H = 1
    rw [← map_pow, ← Subgroup.coe_pow, orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hk),
      Subgroup.coe_one, map_one]

end Erdos1160.CharacterRows
