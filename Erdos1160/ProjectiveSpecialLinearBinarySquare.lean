module

public import Erdos1160.ProjectiveSpecialLinearTypeCensus
public import Erdos1160.BinaryCoreRadicalSmallQuotient
import Erdos1160.OddGLTwoPart
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! # The binary order of projective special linear groups in every dimension above two -/

@[expose] public section

open scoped MatrixGroups
open Finset

namespace Erdos1160

local instance projectiveSpecialLinearPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem ordProj_two_of_odd {n : ℕ} (h : Odd n) : ordProj[2] n = 1 := by
  rw [Nat.factorization_eq_zero_of_not_dvd h.not_two_dvd_nat, pow_zero]

private theorem projective_gl_order_split (r q : ℕ) :
    (∏ i ∈ range r, (q ^ r - q ^ i)) =
      (∏ i ∈ range r, q ^ i) * (∏ i ∈ range r, (q ^ (r - i) - 1)) := by
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (mem_range.mp hi).le]

private theorem projective_gl_even_binary_bound {r q : ℕ} (hq : 1 < q) (heven : Even q) :
    ordProj[2] (∏ i ∈ range r, (q ^ r - q ^ i)) ≤ q ^ (∑ i ∈ range r, i) := by
  let A := ∏ i ∈ range r, q ^ i
  let B := ∏ i ∈ range r, (q ^ (r - i) - 1)
  have hA : 0 < A := prod_pos fun i _ => pow_pos (by omega) i
  have hB : Odd B := Nat.coprime_two_right.mp (Nat.Coprime.prod_left (t := range r) fun i hi =>
    Nat.coprime_two_right.mpr (Nat.Even.sub_odd (Nat.one_le_pow _ _ (by omega))
      (heven.pow_of_ne_zero (by have := mem_range.mp hi; omega : r - i ≠ 0)) odd_one))
  rw [projective_gl_order_split]
  change ordProj[2] (A * B) ≤ _
  rw [Nat.ordProj_mul 2 hA.ne' hB.pos.ne', ordProj_two_of_odd hB, mul_one]
  exact (Nat.ordProj_le 2 hA.ne').trans_eq (prod_pow_eq_pow_sum _ _ _)

private theorem projective_gl_three_odd_binary_bound {q : ℕ} (hq : 1 < q) (ho : Odd q) :
    ordProj[2] (∏ i ∈ range 3, (q ^ 3 - q ^ i)) ≤ q ^ 4 := by
  let C := q ^ 2 + q + 1
  have hC : Odd C := (ho.pow.add_odd ho).add_one
  have hq1 : 0 < q - 1 := by omega
  have hq2 : 0 < q ^ 2 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by decide) hq)
  have hf : q ^ 3 - 1 = (q - 1) * C := by
    dsimp [C]
    zify [show 1 ≤ q by omega, Nat.one_le_pow 3 q (by omega)]
    ring
  have hsplit : (∏ i ∈ range 3, (q ^ 3 - q ^ i)) =
      (q ^ 3 * C) * ((q - 1) * (q ^ 2 - 1) * (q - 1)) := by
    rw [projective_gl_order_split]
    simp only [prod_range_succ, prod_range_zero, Nat.reduceSub, mul_one, one_mul, pow_zero, pow_one, hf]
    ring
  rw [hsplit, Nat.ordProj_mul 2 (ho.pow.mul hC).pos.ne' (Nat.mul_pos (Nat.mul_pos hq1 hq2) hq1).ne',
    ordProj_two_of_odd (ho.pow.mul hC), one_mul]
  calc
    _ ≤ (q - 1) * (q ^ 2 - 1) * (q - 1) := Nat.ordProj_le 2 (Nat.mul_pos (Nat.mul_pos hq1 hq2) hq1).ne'
    _ ≤ q * q ^ 2 * q := Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) (Nat.sub_le _ _)
    _ = _ := by ring

/-- The determinant quotient and the quotient by the center each cost at most q minus one. -/
private theorem projectiveSpecialLinear_order_lower_with_units (r k : ℕ) (hk : 2 + k ≤ r) (F : Type) [Field F] [Fintype F] :
    (Fintype.card F) ^ ((r - 1) * r) * (Fintype.card F - 1) ^ k ≤ Nat.card PSL(r, F) := by
  let : NeZero r := ⟨by omega⟩
  let q := Fintype.card F
  let n := Nat.card PSL(r, F)
  let A := Nat.card (Matrix.GeneralLinearGroup (Fin r) F)
  let z := Nat.card (Subgroup.center SL(r, F))
  let u := Nat.card Fˣ
  have hq : 1 < q := Fintype.one_lt_card
  have hu : u = q - 1 := by
    change Nat.card Fˣ = Fintype.card F - 1
    rw [Nat.card_units, Nat.card_eq_fintype_card]
  have hz : z ≤ u := by
    have he := Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R := F) (0 : Fin r)).toEquiv
    rw [Fintype.card_fin] at he
    exact he.le.trans (Nat.card_le_card_of_injective (rootsOfUnity r F).subtype (rootsOfUnity r F).subtype_injective)
  have hcard : A = n * (z * u) := by
    change Nat.card (Matrix.GeneralLinearGroup (Fin r) F) = Nat.card PSL(r, F) * (Nat.card (Subgroup.center SL(r, F)) * Nat.card Fˣ)
    rw [← mul_assoc, ← (Subgroup.center SL(r, F)).card_eq_card_quotient_mul_card_subgroup, Matrix.card_SL_mul_card_units]
  have hA : A = ∏ i ∈ range r, (q ^ r - q ^ i) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => q ^ r - q ^ i) r]
    exact Matrix.card_GL_field r
  have hlower : (q ^ (r - 1) * u) ^ r ≤ A := by
    rw [hA]
    calc
      _ = ∏ _ ∈ range r, (q ^ (r - 1) * u) := by simp
      _ ≤ _ := prod_le_prod fun i hi => by
        have hle : q ^ i ≤ q ^ (r - 1) :=
          Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hi; omega)
        have hpow : q ^ r = q ^ (r - 1) * q := by
          rw [← pow_succ]; congr 1; omega
        rw [hu, Nat.mul_sub, mul_one, hpow]
        exact Nat.sub_le_sub_left hle _
  have hu0 : 0 < u := Nat.card_pos
  have hzu : u ^ k * (z * u) ≤ u ^ r := by
    calc
      _ ≤ u ^ k * (u * u) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right u hz)
      _ = u ^ (k + 2) := by rw [pow_add, pow_two]
      _ ≤ _ := Nat.pow_le_pow_right hu0 (by omega)
  apply Nat.le_of_mul_le_mul_right (c := z * u) _ (Nat.mul_pos Nat.card_pos hu0)
  calc
    _ = q ^ ((r - 1) * r) * (u ^ k * (z * u)) := by
      change (q ^ _ * (q - 1) ^ k) * (z * u) = _
      rw [← hu, mul_assoc]
    _ ≤ q ^ ((r - 1) * r) * u ^ r := Nat.mul_le_mul_left _ hzu
    _ = (q ^ (r - 1) * u) ^ r := by rw [pow_mul, mul_pow]
    _ ≤ A := hlower
    _ = _ := hcard

private theorem projectiveSpecialLinear_order_lower (r : ℕ) (hr : 2 ≤ r) (F : Type) [Field F] [Fintype F] :
    (Fintype.card F) ^ ((r - 1) * r) ≤ Nat.card PSL(r, F) := by
  simpa only [pow_zero, mul_one] using projectiveSpecialLinear_order_lower_with_units r 0 hr F

private theorem projective_binary_cube_le_lower_square_of_dvd (r : ℕ) (hr : 3 ≤ r) (F : Type) [Field F] [Fintype F]
    {n : ℕ} (hdiv : n ∣ Nat.card (Matrix.GeneralLinearGroup (Fin r) F)) :
    (ordProj[2] n) ^ 3 ≤ ((Fintype.card F) ^ ((r - 1) * r)) ^ 2 := by
  classical
  let : NeZero r := ⟨by omega⟩
  let q := Fintype.card F
  let A := Nat.card (Matrix.GeneralLinearGroup (Fin r) F)
  have hq : 1 < q := Fintype.one_lt_card
  have hbn : ordProj[2] n ≤ ordProj[2] A :=
    Nat.le_of_dvd (Nat.two_pow_pos _) (Nat.ordProj_dvd_ordProj_of_dvd (show A ≠ 0 from Nat.card_pos.ne') hdiv 2)
  have hA : A = ∏ i ∈ range r, (q ^ r - q ^ i) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i : ℕ => q ^ r - q ^ i) r]
    exact Matrix.card_GL_field r
  suffices he : ∃ e, ordProj[2] n ≤ q ^ e ∧ 3 * e ≤ 2 * ((r - 1) * r) by
    obtain ⟨e, he, hexp⟩ := he
    calc
      _ ≤ (q ^ e) ^ 3 := Nat.pow_le_pow_left he _
      _ ≤ (q ^ ((r - 1) * r)) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
  rcases Nat.even_or_odd q with he | ho
  · refine ⟨∑ i ∈ range r, i, hbn.trans (by rw [hA]; exact projective_gl_even_binary_bound hq he), ?_⟩
    have h := sum_range_id_mul_two r
    rw [Nat.mul_comm r (r - 1)] at h
    omega
  · by_cases hr3 : r = 3
    · subst r
      exact ⟨4, hbn.trans (by rw [hA]; exact projective_gl_three_odd_binary_bound hq ho), by decide⟩
    let P : Sylow 2 (Matrix.GeneralLinearGroup (Fin r) F) := default
    have hP := card_sylow_two_gl_field_le_card_pow ho r P
    rw [P.card_eq_multiplicity] at hP
    have h := Nat.mul_le_mul_right r (by omega : 3 ≤ r - 1)
    exact ⟨2 * r, hbn.trans hP, by omega⟩

private theorem projectiveSpecialLinear_card_dvd_general (r : ℕ) [NeZero r] (F : Type) [Field F] [Finite F] :
    Nat.card PSL(r, F) ∣ Nat.card (Matrix.GeneralLinearGroup (Fin r) F) :=
  (Subgroup.center SL(r, F)).card_quotient_dvd_card.trans
    (show Nat.card SL(r, F) ∣ _ from ⟨Nat.card Fˣ, Matrix.card_SL_mul_card_units.symm⟩)

private theorem projectiveSpecialLinear_binary_cube_le_lower_square (r : ℕ) (hr : 3 ≤ r) (F : Type) [Field F] [Fintype F] :
    (ordProj[2] (Nat.card PSL(r, F))) ^ 3 ≤ ((Fintype.card F) ^ ((r - 1) * r)) ^ 2 := by
  let : NeZero r := ⟨by omega⟩
  exact projective_binary_cube_le_lower_square_of_dvd r hr F (projectiveSpecialLinear_card_dvd_general r F)

/-- Every projective special linear terminal of dimension at least three has binary
part at most the square of its odd part, independently of the field characteristic. -/
theorem binaryPartAtMostOddSquare_projectiveSpecialLinear (r : ℕ) (hr : 3 ≤ r) (F : Type) [Field F] [Finite F] :
    BinaryPartAtMostOddSquare (Nat.card PSL(r, F)) := by
  classical
  let := Fintype.ofFinite F
  let n := Nat.card PSL(r, F)
  have hcube : (ordProj[2] n) ^ 3 ≤ n ^ 2 :=
    (projectiveSpecialLinear_binary_cube_le_lower_square r hr F).trans
      (Nat.pow_le_pow_left (projectiveSpecialLinear_order_lower r (by omega) F) 2)
  change ordProj[2] n ≤ oddPart n ^ 2
  apply Nat.le_of_mul_le_mul_left (c := (ordProj[2] n) ^ 2) _ (pow_pos (Nat.two_pow_pos _) _)
  calc
    _ = (ordProj[2] n) ^ 3 := by ring
    _ ≤ n ^ 2 := hcube
    _ = _ := by
      conv_lhs => rw [← two_pow_mul_oddPart n]
      rw [mul_pow]

/-- The same binary comparison holds for each intermediate order between PSL and GL. -/
theorem binaryPartAtMostOddSquare_of_projectiveLinearOrder (r : ℕ) (hr : 3 ≤ r) (F : Type) [Field F] [Finite F]
    {n : ℕ} (hdiv : n ∣ Nat.card (Matrix.GeneralLinearGroup (Fin r) F)) (hn : Nat.card PSL(r, F) ≤ n) :
    BinaryPartAtMostOddSquare n := by
  classical
  let := Fintype.ofFinite F
  have hc := (projective_binary_cube_le_lower_square_of_dvd r hr F hdiv).trans
    (Nat.pow_le_pow_left ((projectiveSpecialLinear_order_lower r (by omega) F).trans hn) 2)
  change ordProj[2] n ≤ oddPart n ^ 2
  apply Nat.le_of_mul_le_mul_left (c := (ordProj[2] n) ^ 2) _ (pow_pos (Nat.two_pow_pos _) _)
  calc
    _ = (ordProj[2] n) ^ 3 := by ring
    _ ≤ n ^ 2 := hc
    _ = _ := by
      conv_lhs => rw [← two_pow_mul_oddPart n]
      rw [mul_pow]

end Erdos1160
