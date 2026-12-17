module

public import Erdos1160.ElementaryKernelMixedCubic
import all Erdos1160.ElementaryKernelMixedCubic

/-!
# Cubic arithmetic for an abelian odd kernel

The kernel and odd quotient masses together pay the defining-prime action
and relator costs, even when the kernel class is an additional choice.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The cubic costs of choosing both odd groups and extending the quotient
fit the same logarithmic cubic bound. -/
theorem abelianKernel_odd_cost_log_le {p : ℕ} (hp : 3 ≤ p) (r s : ℕ) :
    ((r.choose 2 * s + r * (s + 1).choose 2 : ℕ) : ℝ) * Real.logb 2 p +
      (Real.logb 2 ((p : ℝ) ^ r)) ^ 3 / 15 +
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
  rw [elementaryKernel_odd_cost_cast, Real.logb_pow, Real.logb_pow, Real.logb_pow]
  push_cast
  change (r : ℝ) * s * (r + s) / 2 * L + ((r : ℝ) * L) ^ 3 / 15 +
    ((s : ℝ) * L) ^ 3 / 15 ≤ (((r : ℝ) + s) * L) ^ 3 / 15
  nlinarith only [hcross]

/-- The class weights of the abelian kernel and the odd quotient leave
the combined binary action cost unchanged. -/
theorem abelianKernel_mixed_weight_le {p : ℕ} (hp : 3 ≤ p) (a r s : ℕ) :
    (p : ℝ) ^ (r.choose 2 * s + r * (s + 1).choose 2 + 2 * a * r) *
          ((p : ℝ) ^ s) ^ (2 * a) *
          (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ r)) ^ 3 / 15) *
          (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ s)) ^ 3 / 15) ≤
      (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ (r + s))) ^ 3 / 15) *
        ((p : ℝ) ^ (r + s)) ^ (2 * a) := by
  let k := r.choose 2 * s + r * (s + 1).choose 2
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hodd :
      (p : ℝ) ^ k * (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ r)) ^ 3 / 15) *
          (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ s)) ^ 3 / 15) ≤
        (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ (r + s))) ^ 3 / 15) := by
    have heq : (p : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 p) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hp₀, Real.rpow_natCast]
    rw [heq, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (abelianKernel_odd_cost_log_le hp r s)
  change (p : ℝ) ^ (k + 2 * a * r) * ((p : ℝ) ^ s) ^ (2 * a) * _ * _ ≤ _
  rw [pow_add, mul_comm (2 * a) r, pow_mul (p : ℝ) r (2 * a)]
  calc
    _ = ((p : ℝ) ^ k * (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ r)) ^ 3 / 15) *
          (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ s)) ^ 3 / 15)) *
          ((p : ℝ) ^ (r + s)) ^ (2 * a) := by rw [pow_add (p : ℝ) r s, mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hodd (by positivity)

private theorem gWith_abelian_le_log_cubic {b : ℕ} (hb : Odd b) :
    (gWith IsAbelian b : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15) := by
  have hsub : classesWith IsAbelian b ⊆ classesWith (fun G => Group.IsNilpotent G) b := by
    apply Set.image_mono
    rintro G ⟨hG, hcomm⟩
    let : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
    exact ⟨hG, inferInstance⟩
  have hle : gWith IsAbelian b ≤ gWith (fun G => Group.IsNilpotent G) b :=
    Set.ncard_le_ncard hsub (classesWith_finite _ _)
  exact (by exact_mod_cast hle :
    (gWith IsAbelian b : ℝ) ≤ gWith (fun G => Group.IsNilpotent G) b).trans
    (gWith_nilpotent_le_log_cubic hb)

/-- The fixed-kernel and fixed-quotient bound gives the same pointwise
ledger when the abelian kernel class can vary. -/
theorem abelianKernel_mixed_count_le_of_uniform_fiber_bound
    {p a r s f : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : f ≤ gWith IsAbelian (p ^ r) *
      (gWith (HasNormalSylowTwoWithNilpotentComplement (p ^ s)) (2 ^ a * p ^ s) *
        p ^ (r.choose 2 * s + r * (s + 1).choose 2 + 2 * a * r))) :
    (f : ℝ) ≤
      (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ (r + s))) ^ 3 / 15) *
        ((p : ℝ) ^ (r + s)) ^ (2 * a) * g (2 ^ a) := by
  let k := r.choose 2 * s + r * (s + 1).choose 2 + 2 * a * r
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hoddR : Odd (p ^ r) := (hp.odd_of_ne_two hp2).pow
  have hoddS : Odd (p ^ s) := (hp.odd_of_ne_two hp2).pow
  have hquot := normal_sylow_two_nilpotent_complement_classes_le a (p ^ s) hoddS
  have hkcubic := gWith_abelian_le_log_cubic hoddR
  have hqcubic := gWith_nilpotent_le_log_cubic hoddS
  calc
    (f : ℝ) ≤ (gWith IsAbelian (p ^ r) : ℝ) *
        ((gWith (HasNormalSylowTwoWithNilpotentComplement (p ^ s)) (2 ^ a * p ^ s) : ℝ) *
          (p : ℝ) ^ k) := by
      dsimp [k]
      exact_mod_cast hf
    _ ≤ (gWith IsAbelian (p ^ r) : ℝ) *
        ((g (2 ^ a) : ℝ) * ((gWith (fun H => Group.IsNilpotent H) (p ^ s) : ℝ) *
          ((p : ℝ) ^ s) ^ (2 * a)) * (p : ℝ) ^ k) := by
      gcongr
      exact_mod_cast hquot
    _ ≤ (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ r)) ^ 3 / 15) *
        ((g (2 ^ a) : ℝ) * ((2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ s)) ^ 3 / 15) *
          ((p : ℝ) ^ s) ^ (2 * a)) * (p : ℝ) ^ k) := by
      push_cast at hkcubic hqcubic
      gcongr
    _ = ((p : ℝ) ^ k * ((p : ℝ) ^ s) ^ (2 * a) *
          (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ r)) ^ 3 / 15) *
          (2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ s)) ^ 3 / 15)) * g (2 ^ a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (abelianKernel_mixed_weight_le hp3 a r s) (by positivity)

end Erdos1160

/-- info: 'Erdos1160.abelianKernel_mixed_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.abelianKernel_mixed_weight_le

/-- info: 'Erdos1160.abelianKernel_mixed_count_le_of_uniform_fiber_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.abelianKernel_mixed_count_le_of_uniform_fiber_bound
