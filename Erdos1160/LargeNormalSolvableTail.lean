module

public import Erdos1160.LargeOddPartCubicLinearKernelBudget
public import Erdos1160.NormalSolvableHall
public import Erdos1160.OddElementaryRelatorFiberCount

@[expose] public section

open Finset

namespace Erdos1160

/-- Groups with a normal solvable odd Hall subgroup fit any fixed share
of the large odd-part count above the stated cutoff. -/
theorem mul_sum_large_normal_solvable_classes_le {M C m L : ℕ}
    (hpower : PowerUpperBound M C)
    (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (HasNormalSolvable (oddPart n)) n) ≤ g (2 ^ m) := by
  apply mul_sum_large_classes_le_of_cubic_linear_kernel_bound hpower _ hm hM hbudget
  intro a b hb17 hb
  have hoddPart : oddPart (b * 2 ^ a) = b := by
    rw [mul_comm b _, oddPart, Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two hb.not_two_dvd_nat]
  rw [hoddPart]
  have hcount := normal_solvable_hall_classes_le a hb
  have hlog : 0 ≤ Real.logb 2 b :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ b by omega))
  have hkernel : (gWith (fun H => Group.IsSolvable H) b : ℝ) ≤
      (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15 + 2 * Real.logb 2 b) :=
    (odd_solvable_count_le_log_cubic_of_relator_fibers oddElementaryRelatorFiberBound hb).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hlog]))
  calc
    _ ≤ (gWith (fun H => Group.IsSolvable H) b : ℝ) *
        ((g (2 ^ a) : ℝ) * (b : ℝ) ^ (2 * a)) := by exact_mod_cast hcount
    _ ≤ (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15 + 2 * Real.logb 2 b) *
        ((g (2 ^ a) : ℝ) * (b : ℝ) ^ (2 * a)) :=
      mul_le_mul_of_nonneg_right hkernel (by positivity)
    _ = _ := by ring

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_normal_solvable_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_normal_solvable_classes_le
