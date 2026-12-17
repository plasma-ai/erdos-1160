module

public import Erdos1160.StrictHighSixFactorRemainder
import all Erdos1160.StrictHighSixFactorRemainder
import all Erdos1160.StrictBinaryHeavyCatalogueRemainder
import all Erdos1160.StrictHighSocleExcessRemainder

/-! # The eventual count of high binary-heavy terminal families -/

@[expose] public section

open Filter Finset

namespace Erdos1160

/-- Every fixed multiple of the union fits under the power-of-two count eventually. -/
theorem eventually_mul_sum_high_six_factor_le {M C : ℕ} (hpower : PowerUpperBound M C)
    (a : ℕ → ℕ → ℕ) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with
      165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (highBinaryHeavySixFactorClass (a m) m n) n) ≤ g (2 ^ m) := by
  filter_upwards [eventually_ge_atTop (7 * M), eventually_ge_atTop (1024 * L * C)] with m hM hC
  have hcut : M ≤ max 417 (5 * m / 7 + 2) := le_trans (by omega : M ≤ 5 * m / 7 + 2) (le_max_right _ _)
  have hb := hC.trans (Nat.lt_two_pow_self (n := m)).le
  change HighRowCount L m (highBinaryHeavySixFactorClass (a m) m)
  apply highRowCount_or
  · apply highRowCount_or
    · apply highRowCount_or
      · apply highRowCount_or
        · apply mul_sum_high_binary_heavy_catalogue_le_of_budget hpower hcut
          simp only [Nat.mul_assoc] at hb ⊢
          omega
        · apply highRowCount_or
          · apply mul_sum_high_binary_heavy_collective_rank_socle_le (a m) hpower hcut
            simp only [Nat.mul_assoc] at hb ⊢
            omega
          · apply highRowCount_or
            · apply mul_sum_wide_core_socle_normalizer_profiles_le hpower hcut
              simp only [Nat.mul_assoc] at hb ⊢
              omega
            · apply mul_sum_wide_core_socle_regular_orders_le hpower hcut
              simp only [Nat.mul_assoc] at hb ⊢
              omega
      · apply mul_sum_high_terminal_permutation_le hpower hcut
        simp only [Nat.mul_assoc] at hb ⊢
        omega
    · apply highRowCount_or
      · apply mul_sum_high_higherProjectiveDiagonal_radical_quotients_le hpower hcut
        simp only [Nat.mul_assoc] at hb ⊢
        omega
      · apply mul_sum_high_higherProjectiveSocleWithRankTwoQuotient_le hpower hcut
        simp only [Nat.mul_assoc] at hb ⊢
        omega
  · apply mul_sum_high_fiveFactorOrClassical_radical_quotients_le hpower hcut
    simp only [Nat.mul_assoc] at hb ⊢
    omega

end Erdos1160
