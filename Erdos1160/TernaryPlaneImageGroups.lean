module

public import Erdos1160.SolvableGLTwoUpper
public import Erdos1160.SylowCore
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

import all Erdos1160.SolvableGLTwoUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Subgroups of the ternary plane with nonnormal Sylow three-subgroups
-/

@[expose] public section

open Matrix
open scoped MatrixGroups Pointwise

namespace Erdos1160

local instance ternaryPlaneImagePrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

local notation "GL₃₂" => Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)
local notation "SL₃₂" => Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
local notation "D₃₂" => MonoidHom.ker (Matrix.GeneralLinearGroup.det : GL₃₂ →* (ZMod 3)ˣ)

private theorem card_ternary_gl_two : Nat.card GL₃₂ = 48 := by
  rw [Matrix.card_GL_field, ZMod.card, Fin.prod_univ_two]
  decide

private theorem card_ternary_det_ker : Nat.card D₃₂ = 24 := by
  rw [← Nat.card_congr SpecialLinearGroup.toGLKerEquiv.toEquiv,
    Matrix.card_SL_field, ZMod.card, Fin.prod_univ_two]
  decide

private theorem card_ternary_three_part : 3 ^ (Nat.card GL₃₂).factorization 3 = 3 := by
  rw [card_ternary_gl_two, show (48 : ℕ) = 3 ^ 1 * 16 by decide,
    Nat.factorization_mul (by decide) (by decide),
    Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_three,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ (16 : ℕ) by decide)]
  decide

private theorem card_ternary_upper_transvections :
    Nat.card (upperTransvectionHom (ZMod 3)).range = 3 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (upperTransvectionHom_injective (ZMod 3))).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem le_normalizer_upper_of_lower_entry_zero (K : Subgroup GL₃₂)
    (hzero : ∀ g ∈ K, g.val 1 0 = 0) :
    K ≤ Subgroup.normalizer ((upperTransvectionHom (ZMod 3)).range : Set GL₃₂) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro g hg k hk
  obtain ⟨t, rfl⟩ := hk
  have hc := hzero g hg
  have hd : g.val 1 1 ≠ 0 := by
    intro h
    exact (Matrix.GeneralLinearGroup.det_ne_zero g) (by simp [Matrix.det_fin_two, hc, h])
  let s := g.val 0 0 * t.toAdd / g.val 1 1
  have heq : g * upperTransvectionGL t.toAdd = upperTransvectionGL s * g := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gl_two_mul_apply, hc, s]
    field_simp
    ring
  exact ⟨Multiplicative.ofAdd s, (eq_mul_inv_iff_mul_eq).2 heq.symm⟩

private theorem det_ker_le_of_upper_and_not_le_normalizer (K : Subgroup GL₃₂)
    (hU : (upperTransvectionHom (ZMod 3)).range ≤ K)
    (hnormal : ¬ K ≤ Subgroup.normalizer ((upperTransvectionHom (ZMod 3)).range : Set GL₃₂)) :
    D₃₂ ≤ K := by
  have hout : ∃ g ∈ K, g.val 1 0 ≠ 0 := by
    by_contra! hzero
    exact hnormal (le_normalizer_upper_of_lower_entry_zero K hzero)
  obtain ⟨g, hg, hc⟩ := hout
  have hUpper (t : ZMod 3) : upperTransvectionGL t ∈ K :=
    hU ⟨Multiplicative.ofAdd t, rfl⟩
  have hLower := lower_mem_of_upper_and_entry_ne_zero K hUpper g hg hc
  rw [← SpecialLinearGroup.range_toGL_eq_ker_det]
  rintro _ ⟨s, rfl⟩
  apply Matrix.SL2.transvection_induction (fun s : SL₃₂ => SpecialLinearGroup.toGL s ∈ K) _ _ s
  · intro i j hij t
    fin_cases i
    · have hj : j = 1 := by fin_cases j <;> tauto
      subst j
      exact hUpper t
    · have hj : j = 0 := by fin_cases j <;> tauto
      subst j
      exact hLower t
  · intro A B hA hB
    simpa only [map_mul] using K.mul_mem hA hB

/-- A subgroup of the ternary general linear group with a nonnormal
Sylow three-subgroup contains the determinant-one group. -/
theorem ternary_det_ker_le_of_nonnormal_sylow_three {u : ℕ}
    (H : Subgroup GL₃₂) (hH : Nat.card H = 2 ^ u * 3) (P : Sylow 3 H)
    (hnormal : ¬ P.toSubgroup.Normal) : D₃₂ ≤ H := by
  have hPcard : Nat.card P = 3 :=
    (sylow_card_index_of_card_eq_two_pow_mul_prime P (by decide : (3 : ℕ) ≠ 2) hH).1
  let M := P.toSubgroup.map H.subtype
  have hMcard : Nat.card M = 3 :=
    (Nat.card_congr (P.toSubgroup.equivMapOfInjective H.subtype H.subtype_injective).toEquiv).symm.trans
      hPcard
  let S : Sylow 3 GL₃₂ := Sylow.ofCard M (hMcard.trans card_ternary_three_part.symm)
  let U : Sylow 3 GL₃₂ := Sylow.ofCard (upperTransvectionHom (ZMod 3)).range
    (card_ternary_upper_transvections.trans card_ternary_three_part.symm)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq GL₃₂ S U
  let e := MulAut.conj g
  let K := H.map e.toMonoidHom
  let eH := H.equivMapOfInjective e.toMonoidHom e.injective
  have hmap : M.map e.toMonoidHom = U.toSubgroup := by
    rw [← hg]
    rfl
  have hKU : U.toSubgroup ≤ K := hmap ▸ Subgroup.map_mono (Subgroup.map_subtype_le _)
  have hKnormal : ¬ K ≤ Subgroup.normalizer (U.toSubgroup : Set GL₃₂) := by
    intro hn
    let : (U.toSubgroup.subgroupOf K).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hKU).mpr hn
    have hPEq : P.toSubgroup = (U.toSubgroup.subgroupOf K).comap eH.toMonoidHom := by
      ext x
      change x ∈ P.toSubgroup ↔ e (x : GL₃₂) ∈ U.toSubgroup
      rw [← hmap]
      constructor
      · intro hx
        exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
        have hx : z = x := H.subtype_injective (e.injective he)
        exact hx ▸ hz
    apply hnormal
    rw [hPEq]
    infer_instance
  have hKD := det_ker_le_of_upper_and_not_le_normalizer K hKU hKnormal
  intro x hx
  have heD : e x ∈ D₃₂ := (show Subgroup.Normal D₃₂ from inferInstance).conj_mem x hx g
  obtain ⟨y, hy, heq⟩ := hKD heD
  exact (e.injective heq) ▸ hy

/-- A subgroup of the ternary plane of order `2^u * 3` with a nonnormal
Sylow three-subgroup is the special linear group or the full linear group. -/
theorem ternary_plane_image_of_nonnormal_sylow_three {u : ℕ}
    (H : Subgroup GL₃₂) (hH : Nat.card H = 2 ^ u * 3) (P : Sylow 3 H)
    (hnormal : ¬ P.toSubgroup.Normal) :
    (u = 3 ∧ H = D₃₂) ∨ (u = 4 ∧ H = ⊤) := by
  have hD := ternary_det_ker_le_of_nonnormal_sylow_three H hH P hnormal
  have hdiv := Subgroup.card_dvd_of_injective (Subgroup.inclusion hD)
    (Subgroup.inclusion_injective hD)
  rw [card_ternary_det_ker, hH] at hdiv
  have hlow : 3 ≤ u := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((Nat.mul_dvd_mul_iff_right (by decide : 0 < 3)).mp
      (show 2 ^ 3 * 3 ∣ 2 ^ u * 3 from hdiv))
  have hdiv' := H.card_subgroup_dvd_card
  rw [hH, card_ternary_gl_two] at hdiv'
  have hhigh : u ≤ 4 := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    ((Nat.mul_dvd_mul_iff_right (by decide : 0 < 3)).mp
      (show 2 ^ u * 3 ∣ 2 ^ 4 * 3 from hdiv'))
  have hu : u = 3 ∨ u = 4 := by omega
  rcases hu with rfl | rfl
  · refine Or.inl ⟨rfl, (Subgroup.eq_of_le_of_card_ge hD ?_).symm⟩
    rw [hH, card_ternary_det_ker]
    decide
  · refine Or.inr ⟨rfl, H.eq_top_of_card_eq ?_⟩
    rw [hH, card_ternary_gl_two]
    decide

/-- The same classification applies to a group embedded in the ternary plane. -/
theorem ternary_plane_model_of_nonnormal_sylow_three {X : Type*} [Group X] [Finite X] {u : ℕ}
    (hX : Nat.card X = 2 ^ u * 3) (f : X →* GL₃₂) (hf : Function.Injective f)
    (P : Sylow 3 X) (hnormal : ¬ P.toSubgroup.Normal) :
    (u = 3 ∧ Nonempty (X ≃* SL₃₂)) ∨ (u = 4 ∧ Nonempty (X ≃* GL₃₂)) := by
  let e := MonoidHom.ofInjective hf
  let R := P.mapSurjective (f := e.toMonoidHom) e.surjective
  have hRnormal : ¬ R.toSubgroup.Normal := by
    intro h
    exact hnormal ((MulEquiv.normal_map_iff (f := e)).mp h)
  have hcard : Nat.card f.range = 2 ^ u * 3 :=
    (Nat.card_congr e.toEquiv).symm.trans hX
  rcases ternary_plane_image_of_nonnormal_sylow_three f.range hcard R hRnormal with
    ⟨hu, heq⟩ | ⟨hu, heq⟩
  · exact Or.inl ⟨hu, ⟨e.trans ((MulEquiv.subgroupCongr heq).trans
      SpecialLinearGroup.toGLKerEquiv.symm)⟩⟩
  · exact Or.inr ⟨hu, ⟨e.trans ((MulEquiv.subgroupCongr heq).trans Subgroup.topEquiv)⟩⟩

end Erdos1160

/-- info: 'Erdos1160.ternary_det_ker_le_of_nonnormal_sylow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ternary_det_ker_le_of_nonnormal_sylow_three

/-- info: 'Erdos1160.ternary_plane_image_of_nonnormal_sylow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ternary_plane_image_of_nonnormal_sylow_three

/-- info: 'Erdos1160.ternary_plane_model_of_nonnormal_sylow_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ternary_plane_model_of_nonnormal_sylow_three
