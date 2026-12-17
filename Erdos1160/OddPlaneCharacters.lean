module

public import Erdos1160.KleinCharacters
import all Erdos1160.EndomorphismDegrees
import Mathlib.Tactic

/-!
# Characters of an abelian group of order 25

The irreducible characters all have degree one. Comparing the traces
of inversion on characters and on elements gives twelve pairs of
nonprincipal conjugate characters.
-/

@[expose] public section

open Finset
open scoped IsMulCommutative Classical

namespace Erdos1160.OddPlane

variable {A : Type} [Group A] [Fintype A]

theorem inv_value (i : Irr A) (a : A) : i a⁻¹ = starRingEnd ℂ (i a) := by
  obtain ⟨N, _, hN⟩ := i.exists_simple'
  change i.toClassFunction a⁻¹ = starRingEnd ℂ (i.toClassFunction a)
  rw [hN, MonoidAlgebra.moduleCharacter_eq_ofModule'_character,
    MonoidAlgebra.moduleCharacter_eq_ofModule'_character, Representation.char_inv]

theorem orthogonal (hA : Nat.card A = 25) (i j : Irr A) :
    ∑ a : A, i a * starRingEnd ℂ (j a) = if i = j then (25 : ℂ) else 0 := by
  classical
  have h := Irr.cfInner_eq i j
  rw [ClassFunction.cfInner_def, Fintype.card_eq_nat_card, hA] at h
  push_cast at h
  rw [inv_mul_eq_iff_eq_mul₀ (by norm_num : (25 : ℂ) ≠ 0)] at h
  simp only [Irr.coe_apply, mul_ite, mul_one, mul_zero] at h
  exact h

variable [IsMulCommutative A]

theorem card_irr (hA : Nat.card A = 25) : Fintype.card (Irr A) = 25 := by
  rw [← Nat.card_eq_fintype_card, Irr.card_eq_card_conjClasses]
  exact (Nat.card_congr (Equiv.ofBijective _ (ConjClasses.mk_bijective (α := A)))).symm.trans hA

theorem value_one (hA : Nat.card A = 25) (i : Irr A) : i 1 = 1 := by
  classical
  have hsum : ∑ j : Irr A, j.degreeNat ^ 2 = 25 := by
    have h := Irr.sum_sq_degree (G := A)
    simp only [Irr.degreeNat_spec, hA] at h
    exact_mod_cast h
  have hl := Finset.sum_le_sum (s := univ.erase i)
    (f := fun _ : Irr A => 1) (g := fun j : Irr A => j.degreeNat ^ 2)
    (fun j _ => Nat.one_le_pow _ _ j.degreeNat_pos)
  have he := Finset.sum_erase_add univ (fun j : Irr A => j.degreeNat ^ 2) (mem_univ i)
  rw [hsum] at he
  rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ i),
    card_univ, card_irr hA] at hl
  have hv : i.degreeNat = 1 := by nlinarith [i.degreeNat_pos]
  rw [Irr.degreeNat_spec, hv, Nat.cast_one]

theorem dual_pairs (hA : Nat.card A = 25) :
    ∃ f : Irr A → Irr A, (∀ i a, f i a = starRingEnd ℂ (i a)) ∧
      Function.Involutive f ∧ (∀ i, f i = i ↔ i = Irr.one) := by
  classical
  choose f hf using fun i : Irr A => Klein.conjugate_character i
  have hinv : Function.Involutive f := by
    intro i
    exact Irr.ext (fun a => by rw [hf, hf]; simp)
  have hsum (a : A) :
      ∑ i : Irr A, i a * starRingEnd ℂ (f i a) = if a = 1 then (25 : ℂ) else 0 := by
    have he (i : Irr A) : f i a = i a⁻¹ := (hf i a).trans (inv_value i a).symm
    simp only [he, Irr.second_orthogonality, isConj_iff_eq]
    by_cases ha : a = 1
    · subst a
      have hc : Subgroup.centralizer ({1} : Set A) = ⊤ := by
        apply top_unique
        intro y _
        exact Subgroup.mem_centralizer_singleton_iff.mpr (by simp)
      rw [hc, Subgroup.card_top, hA]
      simp
    have hne : a ≠ a⁻¹ := by
      intro h
      have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one
        (show a ^ 2 = 1 by rw [pow_two, ← eq_inv_iff_mul_eq_one]; exact h)) (orderOf_dvd_natCard a)
      rw [hA] at hd
      exact ha (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd))
    simp [hne, ha]
  have hcount : (univ.filter fun i => f i = i).card = 1 := by
    have he : (∑ i : Irr A, ∑ a : A, i a * starRingEnd ℂ (f i a)) = 25 := by
      rw [sum_comm]
      simp [hsum]
    have hiff (i : Irr A) : i = f i ↔ f i = i := eq_comm
    simp only [orthogonal hA, hiff, ← sum_filter,
      sum_const, nsmul_eq_mul] at he
    exact_mod_cast (mul_right_cancel₀ (by norm_num : (25 : ℂ) ≠ 0)
      (he.trans (one_mul _).symm))
  have hone : f Irr.one = Irr.one := Irr.ext fun a => by rw [hf, Irr.one_apply, map_one]
  obtain ⟨j, hj⟩ := card_eq_one.mp hcount
  have hfix (i : Irr A) : f i = i ↔ i = j := by
    simpa [mem_filter] using Finset.ext_iff.mp hj i
  exact ⟨f, hf, hinv, fun i => (hfix i).trans (by rw [← (hfix _).mp hone])⟩

end Erdos1160.OddPlane
