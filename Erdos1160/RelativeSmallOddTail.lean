module

public import Erdos1160.HigmanBound
public import Erdos1160.OddParts
public import Erdos1160.RelativeBinaryCoreCount
public import Erdos1160.RelativeSmallOddCoefficient

/-!
# The odd-part tail with a relatively small odd part
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Orders whose odd part is large enough for the prime-factor estimate
and small enough relative to the binary exponent for the quotient count. -/
def RelativeSmallOddPartOrder (n : ℕ) : Prop :=
  165 ≤ (oddPart n).log2 ∧ 3 * oddPart n ≤ n.factorization 2

/-- The relative binary-core count fits a per-order share of the
Higman lower bound throughout this range. -/
theorem mul_relative_small_odd_order_count_le {M C m L n : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ 2 ^ 165)
    (hm : 7 ≤ m) (hbudget : L * C ≤ 2 ^ m)
    (hn : 0 < n) (hnm : n < 2 ^ m) (hregion : RelativeSmallOddPartOrder n) :
    L * 2 ^ m * g n ≤ g (2 ^ m) := by
  let a := n.factorization 2
  let q := oddPart n
  have heq : 2 ^ a * q = n := two_pow_mul_oddPart n
  have hq : Odd q := odd_oddPart hn.ne'
  have hqpos : 0 < q := by
    by_contra! h
    have hz : q = 0 := by omega
    rw [hz, mul_zero] at heq
    omega
  have hqhigh : 2 ^ 165 ≤ q := (Nat.le_log2 hqpos.ne').mp hregion.1
  have hMa : M ≤ a + 1 := by
    have hqa : 3 * q ≤ a := hregion.2
    omega
  let K : ℕ := ∑ u ∈ range (min a q + 1), q.factorial ^ (u + q.primeFactorsList.length) *
    2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length)
  have hstruct : g n ≤ g (2 ^ a) * K :=
    heq ▸ g_two_pow_mul_odd_relative_binary_core_le (a := a) hq
  have hcoefficient : (K : ℝ) ≤ (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * (m : ℝ)) :=
    relative_small_odd_coefficient_le hq hregion.1 hregion.2 (heq.symm ▸ hnm)
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hcount : (g n : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ)) := by
    calc
      _ ≤ (g (2 ^ a) : ℝ) * K := by exact_mod_cast hstruct
      _ ≤ (C * (2 : ℝ) ^ (higmanExponent (a + 1) - (a : ℝ))) *
            (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * (m : ℝ)) := by
        exact mul_le_mul (hpower a hMa) hcoefficient (by positivity) (by positivity)
      _ = C * (2 : ℝ) ^ (higmanExponent m - (a : ℝ) - 2 * (m : ℝ)) := by
        rw [mul_assoc, ← Real.rpow_add htwo]
        congr 2
        ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by linarith only [show 0 ≤ (a : ℝ) by positivity])) (by positivity)
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hreal : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * g n ≤ g (2 ^ m) := by
    calc
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (m : ℝ) *
          (C * (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) := by gcongr
      _ = ((L : ℝ) * C) * ((2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) := by
        exact mul_le_mul_of_nonneg_right hbudgetR (by positivity)
      _ = (2 : ℝ) ^ higmanExponent m := by
        rw [← Real.rpow_add htwo, ← Real.rpow_add htwo]
        congr 1
        ring
      _ ≤ _ := higman_lower_bound hm
  rw [Real.rpow_natCast] at hreal
  exact_mod_cast hreal

open Classical in
/-- The total contribution of this family fits the same fixed share. -/
theorem mul_sum_relative_small_odd_order_counts_le {M C m L : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ 2 ^ 165)
    (hm : 7 ≤ m) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with RelativeSmallOddPartOrder n, g n) ≤ g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter RelativeSmallOddPartOrder
  have hcard : S.card ≤ 2 ^ m := (card_filter_le _ _).trans (by
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, L * 2 ^ m * g n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hnI, hnR⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnm⟩ := mem_Ico.mp hnI
      exact mul_relative_small_odd_order_count_le hpower hM hm hbudget (by omega) hnm hnR
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end Erdos1160

/-- info: 'Erdos1160.mul_sum_relative_small_odd_order_counts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_relative_small_odd_order_counts_le
