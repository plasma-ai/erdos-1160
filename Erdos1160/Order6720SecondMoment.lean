module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card

@[expose] public section

open Finset

namespace Erdos1160.Order6720

/-- The first and second moments of point multiplicity force two blocks
of size 63 to meet in more than fifteen points. -/
theorem exists_large_intersection {I X : Type*} [Fintype I] [DecidableEq X]
    (U : Finset X) (S : I → Finset X) (hi : Fintype.card I = 105) (hu : U.card ≤ 255)
    (hsub : ∀ i, S i ⊆ U) (hsize : ∀ i, (S i).card = 63) :
    ∃ i j, i ≠ j ∧ 15 < (S i ∩ S j).card := by
  classical
  by_contra! hn
  let w (x : X) (i : I) : ℕ := if x ∈ S i then 1 else 0
  have hrow (i : I) : ∑ x ∈ U, w x i = 63 := by
    simp only [w,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (hsub i),Nat.cast_id,hsize i]
  have hcross (i j : I) : ∑ x ∈ U, w x i * w x j = (S i ∩ S j).card := by
    have he (x : X) : w x i*w x j = if x ∈ S i ∩ S j then 1 else 0 := by
      by_cases h : x ∈ S i <;> by_cases h' : x ∈ S j <;> simp [w,h,h']
    simp only [he,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr
      ((inter_subset_left : S i ∩ S j ⊆ S i).trans (hsub i)),Nat.cast_id]
  have hfirst : ∑ x ∈ U, ∑ i, w x i = 6615 := by
    rw [sum_comm]
    simp [hrow,hi]
  have hper (i : I) : ∑ j, (S i ∩ S j).card ≤ 1623 := calc
    _ ≤ ∑ j : I, (15 + if i=j then 48 else 0) := by
      apply sum_le_sum
      intro j _
      by_cases h : i=j
      · subst j
        simp [hsize]
      · simpa [h] using hn i j h
    _ = _ := by simp [sum_add_distrib,hi]
  have hsq : ∑ x ∈ U, (∑ i, w x i)^2 ≤ 105*1623 := calc
    _ = ∑ i, ∑ x ∈ U, ∑ j, w x i*w x j := by
      simp_rw [sq,sum_mul,mul_sum]
      rw [sum_comm]
    _ = ∑ i, ∑ j, (S i ∩ S j).card := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp_rw [hcross]
    _ ≤ ∑ _i : I, 1623 := sum_le_sum (fun i _ => hper i)
    _ = _ := by simp [hi]
  have hh := sq_sum_le_card_mul_sum_sq (s := U) (f := fun x => ∑ i, w x i)
  rw [hfirst] at hh
  have hbound := hh.trans (Nat.mul_le_mul hu hsq)
  omega

end Erdos1160.Order6720
