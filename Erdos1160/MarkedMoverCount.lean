module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.Index

import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.Perm.Basic

/-!
# Counting permutation groups with a selected mover
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1160

private theorem closure_eq_of_same_coset {G : Type*} [Group G]
    (N : Subgroup G) {s t : G} (h : (s : G ⧸ N) = t) :
    Subgroup.closure ((N : Set G) ∪ {s}) = Subgroup.closure ((N : Set G) ∪ {t}) := by
  have hmember (u v : G) (huv : u⁻¹ * v ∈ N) :
      v ∈ Subgroup.closure ((N : Set G) ∪ {u}) := by
    have hu := Subgroup.subset_closure (k := ((N : Set G) ∪ {u})) (Or.inr (Set.mem_singleton u))
    have hw := Subgroup.subset_closure (k := ((N : Set G) ∪ {u})) (Or.inl huv)
    simpa only [mul_inv_cancel_left] using Subgroup.mul_mem _ hu hw
  apply le_antisymm <;>
    rw [Subgroup.closure_le, Set.union_subset_iff, Set.singleton_subset_iff]
  · exact ⟨fun _ hx => Subgroup.subset_closure (Or.inl hx), hmember t s (QuotientGroup.eq.mp h.symm)⟩
  · exact ⟨fun _ hx => Subgroup.subset_closure (Or.inl hx), hmember s t (QuotientGroup.eq.mp h)⟩

/-- If each model has a generator sending the marked point to the same target,
a coset inside the point stabilizer determines the model. -/
theorem gWith_le_of_marked_mover_models (P : FiniteGrp.{0} → Prop) {n k B : ℕ}
    (N : Subgroup (Perm (Fin 8))) (a b : Fin 8)
    (hN : N ≤ stabilizer (Perm (Fin 8)) a) (hcard : Nat.card N = k)
    (hbudget : 5040 ≤ k * B)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G →
      ∃ t : Perm (Fin 8), t a = b ∧
        Nonempty (G ≃* Subgroup.closure ((N : Set (Perm (Fin 8))) ∪ {t}))) :
    gWith P n ≤ B := by
  classical
  let Ambient := Perm (Fin 8)
  let K := stabilizer Ambient a
  let J := N.subgroupOf K
  let v := Equiv.swap a b
  let A := K ⧸ J
  let rep (q : A) : K := (QuotientGroup.mk_surjective q).choose
  have hrep (q : A) : (rep q : A) = q := (QuotientGroup.mk_surjective q).choose_spec
  let model (q : A) := cls (FiniteGrp.of
    (Subgroup.closure ((N : Set Ambient) ∪ {v * (rep q : Ambient)})))
  have hsub : classesWith P n ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hP⟩, rfl⟩
    obtain ⟨t, ht, ⟨e⟩⟩ := hcover G hG hP
    let s : K := ⟨v⁻¹ * t, by
      change (v⁻¹ * t) a = a
      rw [Perm.mul_apply, ht]
      exact v.symm_apply_eq.mpr (Equiv.swap_apply_left a b).symm⟩
    let q : A := s
    have hq : ((v * (rep q : Ambient)) : Ambient ⧸ N) = t := by
      apply QuotientGroup.eq.mpr
      have hmem := QuotientGroup.eq.mp (hrep q)
      change (rep q : Ambient)⁻¹ * s.val ∈ N at hmem
      rw [mul_inv_rev, mul_assoc]
      exact hmem
    have hmodels := closure_eq_of_same_coset N hq
    exact ⟨q, ((cls_eq_iff G _).mpr ⟨e.trans (MulEquiv.subgroupCongr hmodels.symm)⟩).symm⟩
  have horbit : orbit Ambient a = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact mem_orbit_iff.mpr ⟨Equiv.swap a x, Equiv.swap_apply_left a x⟩
  have hi : K.index = 8 := by
    change (stabilizer Ambient a).index = 8
    rw [index_stabilizer, horbit, Set.ncard_univ, Nat.card_fin]
  have hAmbient : Nat.card Ambient = 40320 := by
    rw [Nat.card_perm, Nat.card_fin]
    decide
  have hK := K.card_mul_index
  rw [hi, hAmbient] at hK
  have hSize : Nat.card K = 5040 := by omega
  have hJ := J.card_mul_index
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN).toEquiv, hcard,
    Subgroup.index_eq_card] at hJ
  change k * Nat.card A = Nat.card K at hJ
  have hp : k * Nat.card A = 5040 := hJ.trans hSize
  have hk : 0 < k := hcard ▸ Nat.card_pos (α := N)
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hsub (Set.finite_range _)
    _ ≤ Nat.card A := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ ≤ B := le_of_mul_le_mul_left (hp.trans_le hbudget) hk

end Erdos1160

/-- info: 'Erdos1160.gWith_le_of_marked_mover_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_le_of_marked_mover_models
