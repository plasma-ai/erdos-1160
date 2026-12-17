module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Multiplicity

/-!
# The two-part of general linear groups over fields of odd order
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem factorization_two_pow_sub_one_add_le {q n : ℕ} (hq : 1 < q)
    (ho : Odd q) (hn : n ≠ 0) :
    (q ^ n - 1).factorization 2 + 1 ≤ (q ^ 2 - 1).factorization 2 + n.factorization 2 := by
  have hLTE := padicValNat.pow_two_sub_one hq ho.not_two_dvd_nat
    (by positivity : 2 * n ≠ 0) (show Even (2 * n) from ⟨n, two_mul n⟩)
  simp_rw [← Nat.factorization_def _ Nat.prime_two] at hLTE
  have hpow : q ^ (2 * n) - 1 = (q ^ n - 1) * (q ^ n + 1) := by
    rw [mul_comm 2 n, pow_mul]
    simpa only [one_pow, mul_comm] using (Nat.pow_two_sub_pow_two (q ^ n) 1)
  have hbase : (q ^ 2 - 1).factorization 2 =
      (q - 1).factorization 2 + (q + 1).factorization 2 := by
    have he : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      simpa only [one_pow, mul_comm] using (Nat.pow_two_sub_pow_two q 1)
    rw [he, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply]
  rw [hpow, Nat.factorization_mul
    (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hn hq)) (by positivity),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn] at hLTE
  simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two] at hLTE
  have heven : 2 ∣ q ^ n + 1 := even_iff_two_dvd.mp (ho.pow.add_odd odd_one)
  have hplus := Nat.prime_two.factorization_pos_of_dvd (by positivity) heven
  omega

private theorem sum_factorization_two_pow_sub_one_add_le {q : ℕ} (hq : 1 < q) (ho : Odd q)
    (d : ℕ) :
    (∑ i ∈ range d, (q ^ (i + 1) - 1).factorization 2) + d ≤
      d * (q ^ 2 - 1).factorization 2 + d.factorial.factorization 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hterm := factorization_two_pow_sub_one_add_le hq ho (Nat.succ_ne_zero d)
    rw [sum_range_succ, Nat.succ_mul, Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero d) (Nat.factorial_ne_zero d), Finsupp.add_apply]
    simp only [Nat.succ_eq_add_one] at hterm ⊢
    omega

/-- The two-adic valuation of an odd-field general linear group order is linear
in the dimension, with coefficient the valuation of the field order squared minus one. -/
theorem factorization_odd_gl_order_two_le {q : ℕ} (hq : 1 < q) (ho : Odd q) (d : ℕ) :
    (∏ i : Fin d, (q ^ d - q ^ i.val)).factorization 2 ≤
      d * (q ^ 2 - 1).factorization 2 := by
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => q ^ d - q ^ i) d]
  rw [Nat.factorization_prod_apply (fun i hi =>
    Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right hq (mem_range.mp hi)))]
  have hsum : (∑ i ∈ range d, (q ^ d - q ^ i).factorization 2) =
      ∑ i ∈ range d, (q ^ (i + 1) - 1).factorization 2 := by
    calc
      _ = ∑ i ∈ range d, (q ^ d - q ^ (d - 1 - i)).factorization 2 :=
        (sum_range_reflect (fun i => (q ^ d - q ^ i).factorization 2) d).symm
      _ = _ := sum_congr rfl ?_
    intro i hi
    have hid := mem_range.mp hi
    have hqpos : 0 < q := by omega
    have hfactor : q ^ d - q ^ (d - 1 - i) = q ^ (d - 1 - i) * (q ^ (i + 1) - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_add, show d - 1 - i + (i + 1) = d by omega]
    rw [hfactor, Nat.factorization_mul (pow_pos hqpos _).ne'
      (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) hq)),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply,
      Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat, nsmul_zero, zero_add]
  rw [hsum]
  have hsumle := sum_factorization_two_pow_sub_one_add_le hq ho d
  have hfact := Nat.factorization_factorial_le_div_pred Nat.prime_two d
  simp only [Nat.reduceSub, Nat.div_one] at hfact
  omega

/-- A Sylow two-subgroup over an odd field of order q has order at most
the dimension-th power of q squared minus one. -/
theorem card_sylow_two_gl_field_le {F : Type*} [Field F] [Fintype F]
    (ho : Odd (Fintype.card F)) (d : ℕ) (P : Sylow 2 (Matrix.GeneralLinearGroup (Fin d) F)) :
    Nat.card P ≤ (Fintype.card F ^ 2 - 1) ^ d := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hval : (Nat.card (Matrix.GeneralLinearGroup (Fin d) F)).factorization 2 ≤
      d * (q ^ 2 - 1).factorization 2 := by
    rw [Matrix.card_GL_field]
    exact factorization_odd_gl_order_two_le hq ho d
  rw [P.card_eq_multiplicity]
  calc
    _ ≤ 2 ^ (d * (q ^ 2 - 1).factorization 2) := Nat.pow_le_pow_right (by decide) hval
    _ = (2 ^ (q ^ 2 - 1).factorization 2) ^ d := by rw [mul_comm, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left
      (Nat.ordProj_le 2 (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by decide) hq))) d

/-- The Sylow two-subgroup order is bounded by the square of the number of vectors. -/
theorem card_sylow_two_gl_field_le_card_pow {F : Type*} [Field F] [Fintype F]
    (ho : Odd (Fintype.card F)) (d : ℕ) (P : Sylow 2 (Matrix.GeneralLinearGroup (Fin d) F)) :
    Nat.card P ≤ Fintype.card F ^ (2 * d) := by
  rw [pow_mul]
  exact (card_sylow_two_gl_field_le ho d P).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

/-- In positive dimension the square of the number of vectors is a strict bound. -/
theorem card_sylow_two_gl_field_lt_card_pow {F : Type*} [Field F] [Fintype F]
    (ho : Odd (Fintype.card F)) {d : ℕ} (hd : 0 < d)
    (P : Sylow 2 (Matrix.GeneralLinearGroup (Fin d) F)) :
    Nat.card P < Fintype.card F ^ (2 * d) := by
  rw [pow_mul]
  exact (card_sylow_two_gl_field_le ho d P).trans_lt
    (Nat.pow_lt_pow_left (Nat.sub_lt (pow_pos Fintype.card_pos _) (by decide)) hd.ne')

end Erdos1160

/-- info: 'Erdos1160.card_sylow_two_gl_field_le_card_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_gl_field_le_card_pow
