module

public import Erdos1160.HigmanDisjointCount

/-!
# Higman comparators in the middle exponents

The finite comparison uses the same dimension for the ordinary and
disjoint family counts. A direct check bounds the loss from removing
bad directions.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

/-- The first-layer dimension used for the comparisons from 28 to 48. -/
def middleHigmanDimension (m : ℕ) : ℕ := (2 * m - 1) / 3

/-- The ordinary Higman numerator for this dimension. -/
def middleHigmanNumerator (m : ℕ) : ℕ :=
  let d := middleHigmanDimension m
  ∏ i : Fin (m - d), (2 ^ (d * (d + 1) / 2) - 2 ^ i.val)

/-- The simultaneous basis-change factor at the chosen dimension. -/
def middleHigmanDenominator (m : ℕ) : ℕ :=
  glCard (middleHigmanDimension m) * glCard (m - middleHigmanDimension m)

private theorem middle_higman_parameters : ∀ m < 49, 28 ≤ m →
    let d := middleHigmanDimension m
    let k := m - d
    k ≤ d * (d + 1) / 2 ∧
      256 * ((2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d))) ≤ middleHigmanNumerator m := by
  decide +kernel

theorem middleHigmanNumerator_pos {m : ℕ} (hm : 28 ≤ m) (hm' : m ≤ 48) :
    0 < middleHigmanNumerator m := by
  have hk := (middle_higman_parameters m (by omega) hm).1
  unfold middleHigmanNumerator
  refine Finset.prod_pos fun i _ => Nat.sub_pos_of_lt ?_
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (i.isLt.trans_le hk)

theorem middleHigmanDenominator_pos (m : ℕ) : 0 < middleHigmanDenominator m := by
  have hgl (n : ℕ) : 0 < glCard n :=
    Finset.prod_pos fun i _ => Nat.sub_pos_of_lt
      ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr i.isLt)
  exact Nat.mul_pos (hgl _) (hgl _)

/-- The disjoint lower bound keeps at least 255 of every 256 parts of the
ordinary comparator in the required middle exponents. -/
theorem middle_higman_gap_bound {m : ℕ} (hm : 28 ≤ m) (hm' : m ≤ 48) :
    255 * middleHigmanNumerator m ≤
      256 * (middleHigmanDenominator m * (g (2 ^ m) - g (2 ^ (m - 1)))) := by
  let d := middleHigmanDimension m
  let k := m - d
  have heq : d + k = m := by unfold k d middleHigmanDimension; omega
  have hparam := middle_higman_parameters m (by omega) hm
  have hcount := disjoint_higman_count d k (by omega) hparam.1
  simp only [heq] at hcount
  change middleHigmanNumerator m ≤ middleHigmanDenominator m * (g (2 ^ m) - g (2 ^ (m - 1))) +
    (2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d)) at hcount
  have hscaled := Nat.mul_le_mul_left 256 hcount
  rw [Nat.mul_add] at hscaled
  have hbad := hparam.2
  change 256 * ((2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d))) ≤ middleHigmanNumerator m at hbad
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.middle_higman_gap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.middle_higman_gap_bound
