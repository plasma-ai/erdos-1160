module

public import Erdos1160.OddGLTwoPart
import all Erdos1160.OddGLTwoPart
public import Mathlib.Algebra.Field.ZMod

/-! # A stronger binary Sylow bound for odd general linear groups -/

@[expose] public section

open Finset

namespace Erdos1160

private theorem ordProj_two_le_two_of_not_four_dvd {n : ℕ} (hn : n ≠ 0) (h4 : ¬ 4 ∣ n) :
    ordProj[2] n ≤ 2 := by
  have hv : n.factorization 2 ≤ 1 := by
    by_contra! h
    exact h4 ((Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr h)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hv

private theorem ordProj_two_sq_sub_one_le {p : ℕ} (hp : 1 < p) :
    ordProj[2] (p ^ 2 - 1) ≤ 2 * (p + 1) := by
  have hfac : p ^ 2 - 1 = (p - 1) * (p + 1) := by
    simpa only [one_pow, mul_comm] using Nat.pow_two_sub_pow_two p 1
  rw [hfac, Nat.ordProj_mul 2 (by omega) (by positivity)]
  by_cases h : 4 ∣ p - 1
  · have h4 : ¬ 4 ∣ p + 1 := by omega
    have h1 := Nat.ordProj_le 2 (by omega : p - 1 ≠ 0)
    have h2 := ordProj_two_le_two_of_not_four_dvd (by positivity : p + 1 ≠ 0) h4
    exact (Nat.mul_le_mul h1 h2).trans (by omega)
  · exact Nat.mul_le_mul (ordProj_two_le_two_of_not_four_dvd (by omega) h) (Nat.ordProj_le 2 (by positivity))

private theorem large_odd_field_cost {p : ℕ} (hp : 5 ≤ p) : (2 * (p + 1)) ^ 3 ≤ p ^ 5 := by
  by_cases hp5 : p = 5
  · subst p
    decide
  have h3 := Nat.pow_le_pow_left (show 2 * (p + 1) ≤ 3 * p by omega) 3
  have h2 : 27 ≤ p ^ 2 := (by decide : 27 ≤ 6 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  calc
    _ ≤ (3 * p) ^ 3 := h3
    _ = 27 * p ^ 3 := by ring
    _ ≤ p ^ 2 * p ^ 3 := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

private theorem three_odd_power_valuation_le_one {n : ℕ} (hn : Odd n) :
    (3 ^ n - 1).factorization 2 ≤ 1 := by
  obtain ⟨k, rfl⟩ := hn
  have hm : (3 : ℕ) ^ (2 * k + 1) ≡ 3 [MOD 4] := by
    have h : (3 : ℕ) ^ 2 ≡ 1 [MOD 4] := by decide
    simpa only [pow_add, pow_mul, pow_one, one_pow, one_mul] using (h.pow k).mul_right 3
  change 3 ^ (2 * k + 1) % 4 = 3 at hm
  have hn0 : 3 ^ (2 * k + 1) - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by decide))
  by_contra! h
  have he : 4 ∣ 3 ^ (2 * k + 1) - 1 := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr h
  omega

private theorem three_gl_sum_bound (d : ℕ) :
    (∑ i ∈ range d, (3 ^ (i + 1) - 1).factorization 2) + (d + 1) / 2 ≤
      2 * d + d.factorial.factorization 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero d),
      Finsupp.add_apply]
    by_cases h : Odd (d + 1)
    · have hv := three_odd_power_valuation_le_one h
      obtain ⟨k, hk⟩ := h
      omega
    · have hv := factorization_two_pow_sub_one_add_le (by decide : 1 < 3) (by decide : Odd 3) (Nat.succ_ne_zero d)
      have h8 : (3 ^ 2 - 1).factorization 2 = 3 := by
        change ((2 : ℕ) ^ 3).factorization 2 = 3
        exact Nat.factorization_pow_self Nat.prime_two
      simp only [h8, Nat.succ_eq_add_one] at hv
      have he := Nat.even_or_odd (d + 1)
      rcases he.resolve_right h with ⟨k, hk⟩
      omega

private theorem three_gl_order_valuation (d : ℕ) :
    2 * (∏ i : Fin d, (3 ^ d - 3 ^ i.val)).factorization 2 ≤ 5 * d := by
  let q : ℕ := 3
  have hq : 1 < q := by decide
  have ho : Odd q := by decide
  change 2 * (∏ i : Fin d, (q ^ d - q ^ i.val)).factorization 2 ≤ 5 * d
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
  have hv := three_gl_sum_bound d
  have hfact := Nat.factorization_factorial_le_div_pred Nat.prime_two d
  simp only [Nat.reduceSub, Nat.div_one] at hfact
  dsimp only [q]
  omega

/-- The cube of a binary Sylow order is at most the fifth power of the vector-space order. -/
theorem card_sylow_two_gl_prime_cube_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    [Fact p.Prime] (d : ℕ) (T : Sylow 2 (Matrix.GeneralLinearGroup (Fin d) (ZMod p))) :
    Nat.card T ^ 3 ≤ ((p ^ d) ^ 5) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [T.card_eq_multiplicity, Matrix.card_GL_field, ZMod.card]
  by_cases hp3 : p = 3
  · subst p
    let v := (∏ i : Fin d, (3 ^ d - 3 ^ i.val)).factorization 2
    have h : 2 * v ≤ 5 * d := three_gl_order_valuation d
    apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    calc
      ((2 ^ v) ^ 3) ^ 2 = 2 ^ (6 * v) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ 2 ^ (15 * d) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (2 ^ 15) ^ d := pow_mul _ _ _
      _ ≤ (3 ^ 10) ^ d := Nat.pow_le_pow_left (by decide) d
      _ = ((3 ^ d) ^ 5) ^ 2 := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
  · have h5 : 5 ≤ p := by
      have hpodd := hp.odd_of_ne_two hp2
      obtain ⟨j, hj⟩ := hpodd
      have := hp.two_le
      omega
    have hv := factorization_odd_gl_order_two_le hp.one_lt (hp.odd_of_ne_two hp2) d
    have h0 := ordProj_two_sq_sub_one_le hp.one_lt
    calc
      _ ≤ (2 ^ (d * (p ^ 2 - 1).factorization 2)) ^ 3 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hv) 3
      _ = ((ordProj[2] (p ^ 2 - 1)) ^ 3) ^ d := by
        simp only [← pow_mul]
        congr 1
        ring
      _ ≤ (p ^ 5) ^ d := Nat.pow_le_pow_left ((Nat.pow_le_pow_left h0 3).trans (large_odd_field_cost h5)) d
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 5 d]

end Erdos1160
