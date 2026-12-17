module

public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card

@[expose] public section

open Finset

namespace Erdos1160.Order13440

/-- A distinguished class of 56 points has incidence multiplicity at most 15 or at least 45.
The resulting second moment forces a pair with intersection larger than 31. -/
theorem exists_large_intersection {I X : Type*} [Fintype I] [DecidableEq X]
    (U V : Finset X) (S : I → Finset X) (hi : Fintype.card I = 105) (hu : U.card ≤ 511)
    (hV : V ⊆ U) (hv : V.card = 56)
    (hsub : ∀ i, S i ⊆ U) (hsize : ∀ i, (S i).card = 127)
    (hmark : ∀ x ∈ V, (univ.filter fun i => x ∈ S i).card ≤ 15 ∨
      45 ≤ (univ.filter fun i => x ∈ S i).card) :
    ∃ i j, i ≠ j ∧ 31 < (S i ∩ S j).card := by
  classical
  by_contra! hn
  let w (x : X) (i : I) : ℕ := if x ∈ S i then 1 else 0
  have hrow (i : I) : ∑ x ∈ U, w x i = 127 := by
    simp only [w,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (hsub i),Nat.cast_id,hsize i]
  have hcross (i j : I) : ∑ x ∈ U, w x i * w x j = (S i ∩ S j).card := by
    have he (x : X) : w x i*w x j = if x ∈ S i ∩ S j then 1 else 0 := by
      by_cases h : x ∈ S i <;> by_cases h' : x ∈ S j <;> simp [w,h,h']
    simp only [he,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr
      ((inter_subset_left : S i ∩ S j ⊆ S i).trans (hsub i)),Nat.cast_id]
  have hfirst : ∑ x ∈ U, ∑ i, w x i = 13335 := by
    rw [sum_comm]
    simp [hrow,hi]
  have hper (i : I) : ∑ j, (S i ∩ S j).card ≤ 3351 := calc
    _ ≤ ∑ j : I, (31 + if i=j then 96 else 0) := by
      apply sum_le_sum
      intro j _
      by_cases h : i=j
      · subst j
        simp [hsize]
      · simpa [h] using hn i j h
    _ = _ := by simp [sum_add_distrib,hi]
  have hsq : ∑ x ∈ U, (∑ i, w x i)^2 ≤ 105*3351 := calc
    _ = ∑ i, ∑ x ∈ U, ∑ j, w x i*w x j := by
      simp_rw [sq,sum_mul,mul_sum]
      rw [sum_comm]
    _ = ∑ i, ∑ j, (S i ∩ S j).card := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [hcross]
    _ ≤ ∑ _i : I, 3351 := sum_le_sum (fun i _ => hper i)
    _ = _ := by simp [hi]
  let m (x : X) := ∑ i, w x i
  have hl (x : X) : 52 * m x + (if x ∈ V then 121 else 0) ≤ (m x)^2 + 676 := by
    by_cases hx : x ∈ V
    · rw [ite_eq_left hx]
      have hm : m x = (univ.filter fun i => x ∈ S i).card := by simp [m,w,sum_boole]
      rcases hmark x hx with he|he
      · have hh : (m x : ℤ) ≤ 15 := by exact_mod_cast hm.trans_le he
        have hp := mul_nonneg (show 0 ≤ 15 - (m x : ℤ) by omega) (show 0 ≤ 37 - (m x : ℤ) by omega)
        zify
        nlinarith
      · have hh : 45 ≤ (m x : ℤ) := by exact_mod_cast he.trans_eq hm.symm
        have hp := mul_nonneg (show 0 ≤ (m x : ℤ) - 15 by omega) (show 0 ≤ (m x : ℤ) - 37 by omega)
        zify
        nlinarith
    · rw [ite_eq_right hx,add_zero]
      zify
      nlinarith [sq_nonneg ((m x : ℤ) - 26)]
  have hh := sum_le_sum (s := U) (fun x _ => hl x)
  have hV' : ∑ x ∈ U, (if x ∈ V then 121 else 0) = 56*121 := by
    rw [sum_ite,filter_mem_eq_inter,inter_eq_right.mpr hV]
    simp [hv]
  change ∑ x ∈ U, m x = 13335 at hfirst
  change ∑ x ∈ U, (m x)^2 ≤ 105*3351 at hsq
  rw [sum_add_distrib,← mul_sum,hfirst,hV',sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at hh
  omega

end Erdos1160.Order13440
