module

public import Erdos1160.FiveFactorNonsolvablePointwise
public import Erdos1160.FiveFactorSolvableBound
public import Erdos1160.FourFactorPointwise
import Erdos1160.HigmanBound
import Erdos1160.PointwiseEleven

/-! # The pointwise comparison for orders with at most five prime factors -/

@[expose] public section

namespace Erdos1160

private theorem short_factor_budget_le {m : ℕ} (hm : 12 ≤ m) :
    32 * (2 ^ m) ^ 5 ≤ g (2 ^ m) := by
  rcases hm.eq_or_lt with rfl | h
  · exact (by decide +kernel : 32 * (2 ^ 12) ^ 5 ≤ Higman.higmanLowerBoundEval 12).trans
      (Higman.higmanLowerBoundEval_le 12)
  have hpos : 0 ≤ (m : ℝ) - 13 := sub_nonneg.mpr (by exact_mod_cast (show 13 ≤ m by omega))
  have hgap : (5 : ℝ) + 5 * m ≤ higmanExponent m := by
    rw [← sub_nonneg]
    have heq : higmanExponent m - (5 + 5 * (m : ℝ)) =
        (2 * ((m : ℝ) - 13) ^ 3 + 66 * ((m : ℝ) - 13) ^ 2 +
          573 * ((m : ℝ) - 13) + 500) / 27 := by
      unfold higmanExponent
      ring
    rw [heq]
    positivity
  have hpow : ((32 * (2 ^ m) ^ 5 : ℕ) : ℝ) = (2 : ℝ) ^ (5 + 5 * (m : ℝ)) := by
    calc
      _ = (2 : ℝ) ^ (5 + m * 5) := by push_cast; rw [pow_add, pow_mul]; norm_num
      _ = _ := by rw [← Real.rpow_natCast]; push_cast; ring_nf
  exact_mod_cast hpow.le.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap).trans
    (higman_lower_bound (by omega)))

/-- The original inequality for every order with at most five prime factors,
counted with multiplicity, at every dyadic cutoff. -/
theorem g_le_g_two_pow_of_primeFactorsList_length_le_five {n m : ℕ} (hn : 0 < n)
    (hnm : n ≤ 2 ^ m) (hΩ : n.primeFactorsList.length ≤ 5) : g n ≤ g (2 ^ m) := by
  by_cases h₄ : n.primeFactorsList.length ≤ 4
  · exact g_le_g_two_pow_of_primeFactorsList_length_le_four hn hnm h₄
  by_cases hm : m ≤ 11
  · exact pointwise_le_eleven hn hnm hm
  by_cases hsmall : n ≤ 2 ^ 11
  · exact (pointwise_le_eleven hn hsmall (by decide)).trans (g_pow_mono (by omega))
  have hsol := gWith_solvable_le_of_factor_length_five hn (by omega)
  have hns := gWith_nonsolvable_le_of_primeFactorsList_length_le_five (by omega) hΩ
  have hpower := Nat.pow_le_pow_left hnm 5
  have hbase : 2 ^ 11 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hfloor : (2 ^ 11 : ℕ) ^ 5 ≤ (2 ^ m) ^ 5 := Nat.pow_le_pow_left hbase 5
  rw [g_eq_solvable_add_nonsolvable]
  exact (show _ ≤ 32 * (2 ^ m) ^ 5 by omega).trans (short_factor_budget_le (by omega))

end Erdos1160

/-- info: 'Erdos1160.g_le_g_two_pow_of_primeFactorsList_length_le_five' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_g_two_pow_of_primeFactorsList_length_le_five
