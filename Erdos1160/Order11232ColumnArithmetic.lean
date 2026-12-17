module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

public section

open Finset
namespace Erdos1160.Order11232

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- On the permitted rows, only degree 32 contributes a nonzero residue modulo three. -/
private theorem row_residue (w u : ℤ) (d : ℕ) (hw : w.natAbs ≤ 4) (hd : 3 ≤ d)
    (hle : d ≤ 105) (hdiv : d ∣ 11232) (hm : (13 : ℤ) ∣ 2*(d : ℤ)-w)
    (hp : (2 : ℤ) ∣ w-u) :
    (3 : ℤ) ∣ w*(d : ℤ) - (if u ≠ 0 ∧ d=32 then 1 else 0) := by
  by_cases h3 : 3 ∣ d
  · have he : d ≠ 32 := by omega
    simp only [he,and_false,ite_false,sub_zero]
    exact dvd_mul_of_dvd_right (by exact_mod_cast h3 : (3 : ℤ) ∣ (d : ℤ)) _
  have test : ∀ n : Fin 106, 3 ≤ n.val → n.val ∣ 11232 → ¬3 ∣ n.val →
      n.val = 4 ∨ n.val = 8 ∨ n.val = 16 ∨ n.val = 32 ∨ 13 ∣ n.val := by decide +kernel
  rcases test ⟨d,by omega⟩ hd hdiv h3 with h|h|h|h|h
  · change d=4 at h; subst d; omega
  · change d=8 at h; subst d; rw [show w=3 by omega]; norm_num
  · change d=16 at h; subst d; omega
  · change d=32 at h; subst d
    have hw' : w = -1 := by omega
    have hn : u ≠ 0 := by omega
    rw [hw']; norm_num [hn]
  · change 13 ∣ d at h
    have hd' : (13 : ℤ) ∣ (d : ℤ) := by exact_mod_cast h
    have hw' : w=0 := by omega
    have he : d≠32 := by omega
    simp [hw',he]

theorem false_of_columns {I : Type*} [Fintype I] [DecidableEq I]
    (e : I) (d : I → ℕ) (w u : I → ℤ)
    (he : d e = 1 ∧ w e = 2 ∧ u e = 0)
    (hd : ∀ i, i ≠ e → 3 ≤ d i ∧ d i ≤ 105 ∧ d i ∣ 11232)
    (hmod : ∀ i, (13 : ℤ) ∣ 2 * (d i : ℤ) - w i)
    (hpar : ∀ i, (2 : ℤ) ∣ w i - u i)
    (hww : ∑ i, w i ^ 2 = 26) (huu : ∑ i, u i ^ 2 = 2)
    (hdw : ∑ i, w i * (d i : ℤ) = 0) (hdu : ∑ i, u i * (d i : ℤ) = 0) : False := by
  classical
  let A := (univ.erase e).filter fun i => w i ≠ 0 ∨ u i ≠ 0
  have hsum (f : I → ℤ) (hz : ∀ i, w i = 0 → u i = 0 → f i = 0) :
      f e + ∑ i ∈ A, f i = ∑ i, f i := by
    have h := sum_filter_add_sum_filter_not (univ.erase e) (fun i => w i ≠ 0 ∨ u i ≠ 0) f
    have hb : (∑ i ∈ (univ.erase e).filter (fun i => ¬ (w i ≠ 0 ∨ u i ≠ 0)), f i) = 0 := by
      apply sum_eq_zero
      intro i hi
      have hh := (mem_filter.mp hi).2
      exact hz i (by tauto) (by tauto)
    rw [hb, add_zero] at h
    exact (congrArg (f e + ·) h).trans (add_sum_erase _ _ (mem_univ e))
  have hnw : ∑ i ∈ A, w i ^ 2 = 22 := by
    have h := (hsum (fun i => w i ^ 2) (fun i hw _ => by simp [hw])).trans hww
    rw [he.2.1] at h
    omega
  have hnu : ∑ i ∈ A, u i ^ 2 = 2 := by
    have h := (hsum (fun i => u i ^ 2) (fun i _ hu => by simp [hu])).trans huu
    simpa [he.2.2] using h
  have hdw' : ∑ i ∈ A, w i * (d i : ℤ) = -2 := by
    have h := (hsum (fun i => w i * (d i : ℤ)) (fun i hw _ => by simp [hw])).trans hdw
    rw [he.1,he.2.1] at h
    omega
  have hdu' : ∑ i ∈ A, u i * (d i : ℤ) = 0 := by
    have h := (hsum (fun i => u i * (d i : ℤ)) (fun i _ hu => by simp [hu])).trans hdu
    simpa [he.2.2] using h
  have natw : ∑ i ∈ A, (w i).natAbs ^ 2 = 22 := by
    exact_mod_cast (show ∑ i ∈ A, (((w i).natAbs ^ 2 : ℕ) : ℤ) = 22 by
      simpa only [Nat.cast_pow,Int.natCast_natAbs,sq_abs] using hnw)
  have natu : ∑ i ∈ A, (u i).natAbs ^ 2 = 2 := by
    exact_mod_cast (show ∑ i ∈ A, (((u i).natAbs ^ 2 : ℕ) : ℤ) = 2 by
      simpa only [Nat.cast_pow,Int.natCast_natAbs,sq_abs] using hnu)
  have smallW (i : I) (hi : i ∈ A) : (w i).natAbs ≤ 4 := by
    have h := (single_le_sum (fun j _ => Nat.zero_le ((w j).natAbs ^ 2)) hi).trans_eq natw
    by_contra! hbad
    have := Nat.pow_le_pow_left (show 5 ≤ (w i).natAbs by omega) 2
    omega
  have ucase (i : I) (hi : i ∈ A) : u i = 0 ∨ u i = 1 ∨ u i = -1 := by
    have h := (single_le_sum (fun j _ => Nat.zero_le ((u j).natAbs ^ 2)) hi).trans_eq natu
    have hsmall : (u i).natAbs ≤ 1 := by
      by_contra! hbad
      have := Nat.pow_le_pow_left (show 2 ≤ (u i).natAbs by omega) 2
      omega
    omega
  let B := A.filter fun i => u i ≠ 0
  have sumB (f : I → ℤ) (hz : ∀ i, u i = 0 → f i = 0) :
      ∑ i ∈ B, f i = ∑ i ∈ A, f i := by
    dsimp only [B]
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : u i=0 <;> simp [h,hz]
  have hsize : B.card = 2 := by
    have hh := (sumB (fun i => u i ^ 2) (fun i h => by simp [h])).trans hnu
    have ho (i : I) (hi : i ∈ B) : u i ^ 2 = (1 : ℤ) := by
      obtain ⟨hA,hne⟩ := mem_filter.mp hi
      rcases (ucase i hA).resolve_left hne with h|h <;> rw [h] <;> decide
    rw [sum_congr rfl ho] at hh
    have hc : (B.card : ℤ) = 2 := by simpa using hh
    exact_mod_cast hc
  obtain ⟨i,j,hij,hB⟩ := card_eq_two.mp hsize
  have hpair (k : I) (hk : k ∈ B) : u k = 1 ∨ u k = -1 := by
    obtain ⟨hA,hne⟩ := mem_filter.mp hk
    exact (ucase k hA).resolve_left hne
  have hi : i ∈ B := by rw [hB]; simp
  have hj : j ∈ B := by rw [hB]; simp
  have hduB := (sumB (fun k => u k * (d k : ℤ)) (fun k hk => by simp [hk])).trans hdu'
  rw [hB, sum_pair hij] at hduB
  have hde : d i = d j := by
    have hdi := (hd i (mem_erase.mp (mem_filter.mp (mem_filter.mp hi).1).1).1).1
    have hdj := (hd j (mem_erase.mp (mem_filter.mp (mem_filter.mp hj).1).1).1).1
    rcases hpair i hi with hi'|hi' <;> rcases hpair j hj with hj'|hj' <;>
      rw [hi',hj'] at hduB <;> omega
  let v (k : I) : ℤ := if u k ≠ 0 ∧ d k = 32 then 1 else 0
  have hv : (3 : ℤ) ∣ ∑ k ∈ A, (w k * (d k : ℤ) - v k) :=
    Finset.dvd_sum (fun k hk => by
      obtain ⟨hl,hh,hdiv⟩ := hd k (mem_erase.mp (mem_filter.mp hk).1).1
      exact row_residue _ _ _ (smallW k hk) hl hh hdiv (hmod k) (hpar k))
  rw [sum_sub_distrib,hdw', ← sumB v (fun k hk => by simp [v,hk]),hB,sum_pair hij] at hv
  have hni := (mem_filter.mp hi).2
  have hnj := (mem_filter.mp hj).2
  change u i ≠ 0 at hni
  change u j ≠ 0 at hnj
  by_cases hj32 : d j = 32 <;> simp [v,hni,hnj,hde,hj32] at hv

end Erdos1160.Order11232
