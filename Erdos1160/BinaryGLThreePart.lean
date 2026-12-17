module

public import Erdos1160.HigmanLinearAutOrder

import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Multiplicity

/-!
# The 3-part of the order of the binary general linear group
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

private theorem factorization_three_two_pow_odd (r : ℕ) :
    (2 ^ (2 * r + 1) - 1).factorization 3 = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hd
  have hmod : 2 ^ (2 * r + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h := congrArg (fun n => n % 3)
    (Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.two_pow_pos (2 * r + 1))))
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, hmod] at h
  omega

private theorem factorization_three_two_pow_even (r : ℕ) :
    (2 ^ (2 * (r + 1)) - 1).factorization 3 = 1 + (r + 1).factorization 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, Nat.factorization_def _ Nat.prime_three,
    Nat.factorization_def (r + 1) Nat.prime_three]
  have h := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1) (by decide) (by decide)
    (by decide) (by decide) (Nat.succ_ne_zero r)
  simpa only [one_pow, show 4 - 1 = 3 by decide, padicValNat_self] using h

private theorem sum_factorization_three_even_prefix (r : ℕ) :
    (∑ i ∈ range (2 * r), (2 ^ (i + 1) - 1).factorization 3) =
      r + r.factorial.factorization 3 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih,
      factorization_three_two_pow_odd,
      show 2 * r + 1 + 1 = 2 * (r + 1) by omega, factorization_three_two_pow_even,
      Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero r) (Nat.factorial_ne_zero r)]
    simp only [Finsupp.add_apply, Nat.succ_eq_add_one]
    omega

/-- The exponent of three in `|GL(d,2)|` equals `⌊d/2⌋ + v₃(⌊d/2⌋!)`. -/
theorem factorization_glCard_three (d : ℕ) :
    (glCard d).factorization 3 = d / 2 + (d / 2).factorial.factorization 3 := by
  unfold glCard
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => 2 ^ d - 2 ^ i) d]
  rw [Nat.factorization_prod_apply (fun i hi =>
    Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_right (by decide) (mem_range.mp hi)))]
  have hsum : (∑ i ∈ range d, (2 ^ d - 2 ^ i).factorization 3) =
      ∑ i ∈ range d, (2 ^ (i + 1) - 1).factorization 3 := by
    calc
      _ = ∑ i ∈ range d, (2 ^ d - 2 ^ (d - 1 - i)).factorization 3 :=
        (sum_range_reflect (fun i => ((2 : ℕ) ^ d - 2 ^ i).factorization 3) d).symm
      _ = _ := sum_congr rfl ?_
    intro i hi
    have hid := mem_range.mp hi
    have hfactor : 2 ^ d - 2 ^ (d - 1 - i) =
        2 ^ (d - 1 - i) * (2 ^ (i + 1) - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_add, show d - 1 - i + (i + 1) = d by omega]
    rw [hfactor, Nat.factorization_mul (by positivity)
      (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow (by omega) (by decide : 1 < (2 : ℕ)))),
      Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ (2 : ℕ)), mul_zero, zero_add]
  rw [hsum]
  obtain hd | hd : d = 2 * (d / 2) ∨ d = 2 * (d / 2) + 1 := by omega
  · conv_lhs => rw [hd, sum_factorization_three_even_prefix]
  · conv_lhs => rw [hd, sum_range_succ, factorization_three_two_pow_odd, add_zero,
      sum_factorization_three_even_prefix]

/-- In particular, the exponent of three in `|GL(d,2)|` is at most `d`. -/
theorem factorization_glCard_three_le (d : ℕ) : (glCard d).factorization 3 ≤ d := by
  rw [factorization_glCard_three]
  have h := Nat.factorization_factorial_le_div_pred Nat.prime_three (d / 2)
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.factorization_glCard_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.factorization_glCard_three
