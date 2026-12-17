module

public import Erdos1160.LargeOddPartCubicLinearKernelBudget
public import Erdos1160.NormalSylowTwoNilpotentActionCover
import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The odd-prime action and relator costs add to the symmetric cubic cross term. -/
theorem elementaryKernel_odd_cost_cast (r s : ℕ) :
    ((r.choose 2 * s + r * (s + 1).choose 2 : ℕ) : ℝ) =
      (r : ℝ) * s * ((r : ℝ) + s) / 2 := by
  push_cast
  rw [Nat.cast_choose_two, Nat.cast_choose_two]
  push_cast
  ring

private theorem prime_logb_square_ge {p : ℕ} (hp : 3 ≤ p) :
    (5 / 2 : ℝ) ≤ (Real.logb 2 p) ^ 2 := by
  have hL : (84 / 53 : ℝ) ≤ Real.logb 2 p :=
    oddOrderLogThreeLower_lt_logb.le.trans
      (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp))
  exact (show (5 / 2 : ℝ) ≤ (84 / 53 : ℝ) ^ 2 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hL 2)

/-- Adding the odd-kernel extension cost preserves the coefficient one fifteenth
in the base-two logarithmic cubic bound. -/
theorem elementaryKernel_odd_cost_log_le {p : ℕ} (hp : 3 ≤ p) (r s : ℕ) :
    ((r.choose 2 * s + r * (s + 1).choose 2 : ℕ) : ℝ) * Real.logb 2 p +
      (Real.logb 2 ((p : ℝ) ^ s)) ^ 3 / 15 ≤
        (Real.logb 2 ((p : ℝ) ^ (r + s))) ^ 3 / 15 := by
  let L := Real.logb 2 (p : ℝ)
  have hL : 0 ≤ L := Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ p by omega))
  have hsq : (5 / 2 : ℝ) ≤ L ^ 2 := prime_logb_square_ge hp
  have hcross :
      (r : ℝ) * s * (r + s) / 2 * L ≤
        ((r : ℝ) * L) * ((s : ℝ) * L) * (((r : ℝ) + s) * L) / 5 := by
    nlinarith only [mul_nonneg (show 0 ≤ (r : ℝ) * s * (r + s) * L by positivity)
      (sub_nonneg.mpr hsq)]
  rw [elementaryKernel_odd_cost_cast, Real.logb_pow, Real.logb_pow]
  push_cast
  change (r : ℝ) * s * (r + s) / 2 * L + ((s : ℝ) * L) ^ 3 / 15 ≤
    (((r : ℝ) + s) * L) ^ 3 / 15
  nlinarith only [hcross, show 0 ≤ ((r : ℝ) * L) ^ 3 by positivity]

/-- The extension cost and the quotient weight have the required cubic and
binary-action bound for the full odd part. -/
theorem elementaryKernel_mixed_weight_le {p : ℕ} (hp : 3 ≤ p) (a r s : ℕ) :
    (p : ℝ) ^ (r.choose 2 * s + r * (s + 1).choose 2 + 2 * a * r) *
          ((p : ℝ) ^ s) ^ (2 * a) *
          (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ s)) ^ 3 / 15) ≤
      (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ (r + s))) ^ 3 / 15) *
        ((p : ℝ) ^ (r + s)) ^ (2 * a) := by
  let k := r.choose 2 * s + r * (s + 1).choose 2
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hodd :
      (p : ℝ) ^ k * (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ s)) ^ 3 / 15) ≤
        (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ (r + s))) ^ 3 / 15) := by
    have heq : (p : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 p) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hp₀, Real.rpow_natCast]
    rw [heq, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (elementaryKernel_odd_cost_log_le hp r s)
  change (p : ℝ) ^ (k + 2 * a * r) * ((p : ℝ) ^ s) ^ (2 * a) * _ ≤ _
  rw [pow_add, mul_comm (2 * a) r, pow_mul (p : ℝ) r (2 * a)]
  calc
    _ = ((p : ℝ) ^ k * (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ s)) ^ 3 / 15)) *
          ((p : ℝ) ^ (r + s)) ^ (2 * a) := by rw [pow_add (p : ℝ) r s, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hodd (by positivity)

/-- The quotient class bound and the fixed-quotient extension count give
the dyadic pointwise ledger for a specified elementary kernel rank. -/
theorem elementaryKernel_mixed_count_le_of_uniform_quotient_bound
    {p a r s f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : f ≤ gWith (HasNormalSylowTwoWithNilpotentComplement (p ^ s)) (2 ^ a * p ^ s) *
      p ^ (r.choose 2 * s + r * (s + 1).choose 2 + 2 * a * r)) :
    (f : ℝ) ≤
      (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ (r + s))) ^ 3 / 15) *
        ((p : ℝ) ^ (r + s)) ^ (2 * a) * g (2 ^ a) := by
  let k := r.choose 2 * s + r * (s + 1).choose 2 + 2 * a * r
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hodd : Odd (p ^ s) := (hp.odd_of_ne_two hp2).pow
  have hquot := normal_sylow_two_nilpotent_complement_classes_le a (p ^ s) hodd
  have hcubic := gWith_nilpotent_le_log_cubic hodd
  calc
    (f : ℝ) ≤ (gWith (HasNormalSylowTwoWithNilpotentComplement (p ^ s)) (2 ^ a * p ^ s) : ℝ)
        * (p : ℝ) ^ k := by
      dsimp [k]
      exact_mod_cast hf
    _ ≤ (g (2 ^ a) : ℝ) * ((gWith (fun H => Group.IsNilpotent H) (p ^ s) : ℝ) *
          ((p : ℝ) ^ s) ^ (2 * a)) * (p : ℝ) ^ k := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hquot
    _ ≤ (g (2 ^ a) : ℝ) * ((2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ s)) ^ 3 / 15) *
          ((p : ℝ) ^ s) ^ (2 * a)) * (p : ℝ) ^ k := by
      push_cast at hcubic
      gcongr
    _ = ((p : ℝ) ^ k * ((p : ℝ) ^ s) ^ (2 * a) *
          (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ s)) ^ 3 / 15)) * g (2 ^ a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (elementaryKernel_mixed_weight_le hp3 a r s) (by positivity)

/-- The linear term of the sharp dyadic ledger pays for summing the
pointwise count over the possible elementary kernel ranks. -/
theorem elementaryKernel_mixed_rank_multiplicity_paid {a b e f : ℕ}
    (hb : 0 < b) (he : e ≤ b)
    (hf : (f : ℝ) ≤ e * ((2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15) *
      (b : ℝ) ^ (2 * a) * g (2 ^ a))) :
    (f : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15 + 2 * Real.logb 2 b) *
      (b : ℝ) ^ (2 * a) * g (2 ^ a) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlog : 0 ≤ Real.logb 2 b := Real.logb_nonneg (by norm_num) hb1
  have heR : (e : ℝ) ≤ (2 : ℝ) ^ (2 * Real.logb 2 b) := by
    calc
      _ ≤ (b : ℝ) := by exact_mod_cast he
      _ = (2 : ℝ) ^ Real.logb 2 b :=
        (Real.rpow_logb (by norm_num) (by norm_num) hbR).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (2 : ℝ) ^ (2 * Real.logb 2 b) * ((2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15) *
          (b : ℝ) ^ (2 * a) * g (2 ^ a)) :=
      hf.trans (mul_le_mul_of_nonneg_right heR (by positivity))
    _ = _ := by ring

end Erdos1160

/-- info: 'Erdos1160.elementaryKernel_mixed_count_le_of_uniform_quotient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryKernel_mixed_count_le_of_uniform_quotient_bound
