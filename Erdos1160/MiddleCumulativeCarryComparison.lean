module

public import Erdos1160.DyadicThreeCarry
public import Erdos1160.HigmanMiddleComparator
public import Erdos1160.MiddleCumulativeCarryRows
public import Erdos1160.MiddleCumulativeComparison

/-!
# The cumulative comparisons from exponent 25 to 28

The new group counts enter through the upper half of each dyadic interval.
The restored dyadic term is bounded by the normal Sylow three contribution at three times its order.
The preexisting subtotal is carried forward from the earlier row.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The upper-half count and its normal Sylow three contribution for the carry rows. -/
structure MiddleCarryCountBounds : Prop where
  upperHalf : ∀ m, 25 ≤ m → m ≤ 28 →
    ∑ n ∈ Ico (2 ^ (m - 1) + 1) (2 ^ m), g n ≤ middleCarryUpperHalfCap m
  normalThree : ∀ m, 25 ≤ m → m ≤ 28 →
    gWith (HasNormalPrime 3) (3 * 2 ^ (m - 2)) ≤ 2 * middleCarryOddPartThreeCap m

/-- The verified carry estimate bounds the excluded sum at every exponent from 24 to 28. -/
theorem cumulativeWithoutPredecessor_le_middle_carry_cap {m : ℕ} (hm : 24 ≤ m) (hm' : m ≤ 28)
    (h24 : cumulativeWithoutPredecessor 24 ≤ 2 ^ 777) (hcounts : MiddleCarryCountBounds) :
    cumulativeWithoutPredecessor m ≤ middleCarryExcludedCap m := by
  have hsteps (t : ℕ) (ht : 25 ≤ t) (_ : t ≤ 28) :
      cumulativeWithoutPredecessor t ≤ cumulativeWithoutPredecessor (t - 1) + g (2 ^ (t - 2)) +
        ∑ n ∈ Ico (2 ^ (t - 1) + 1) (2 ^ t), g n := by
    have h := cumulativeWithoutPredecessor_succ (m := t - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.sub_sub] at h
    exact h.le
  have hrestored (t : ℕ) (ht : 25 ≤ t) (ht' : t ≤ 28) :
      g (2 ^ (t - 2)) ≤ middleCarryOddPartThreeCap t := by
    have htwo := two_mul_g_two_pow_le_normal_three_classes (a := t - 2) (by omega)
    have hthree := hcounts.normalThree t ht ht'
    omega
  exact middle_excluded_cap_of_carry h24 hsteps hrestored hcounts.upperHalf m hm hm'

/-- Separate upper-half and normal Sylow three bounds supply the count
at this exponent once the predecessor is carried. -/
theorem cumulative_middle_of_carry_bounds {m : ℕ} (hm : 25 ≤ m) (hm' : m ≤ 28)
    (h24 : cumulativeWithoutPredecessor 24 ≤ 2 ^ 777) (hcounts : MiddleCarryCountBounds) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hbudget := cumulativeWithoutPredecessor_le_middle_carry_cap (by omega) hm' h24 hcounts
  have hdim : middleCarryDimension m + middleCarryWidth m = m := by
    interval_cases m <;> decide
  have hk : middleCarryWidth m ≤ middleCarryPositionCount m := by
    interval_cases m <;> decide
  have hpos : 0 < middleCarryDimension m + middleCarryWidth m := by omega
  have hgap := Higman.lt_disjoint_higman_gap_of_certificate (middleCarryDimension m)
    (middleCarryWidth m) (middleCarryExcludedCap m) hpos hk (middle_carry_caps_lt_spanning m (by omega) hm)
  rw [hdim] at hgap
  exact cumulative_lt_of_without_predecessor_lt (by omega) (hbudget.trans_lt hgap)

/-- The first two strict comparisons, the earlier row counts, and the carry
bounds provide the finite cumulative range through exponent 28. -/
theorem finiteCumulative_29_of_carry_seed (hearly : FiniteCumulative 13)
    (hmiddle : ∀ m, 13 ≤ m → m ≤ 24 → cumulativeWithoutPredecessor m ≤ (middleCumulativeRow m).upper)
    (hcarry : MiddleCarryCountBounds) : FiniteCumulative 29 := by
  intro m hm11 hm29
  by_cases hm25 : 25 ≤ m
  · have h24 : cumulativeWithoutPredecessor 24 ≤ 2 ^ 777 := hmiddle 24 (by decide) (by decide)
    exact cumulative_middle_of_carry_bounds hm25 (by omega) h24 hcarry
  by_cases hm13 : 13 ≤ m
  · exact cumulative_middle_of_count_bound (by omega) (by omega) (hmiddle m hm13 (by omega))
  · exact hearly m hm11 (by omega)

/-- The group count inputs for the earlier rows and the two carry inputs
provide the finite cumulative range through exponent 28. -/
theorem finiteCumulative_29_of_carry_bounds (hearly : FiniteCumulative 12)
    (hmiddle : ∀ m, 12 ≤ m → m ≤ 24 → cumulativeWithoutPredecessor m ≤ (middleCumulativeRow m).upper)
    (hcarry : MiddleCarryCountBounds) : FiniteCumulative 29 := by
  apply finiteCumulative_29_of_carry_seed _ (fun m hm hm' => hmiddle m (by omega) hm') hcarry
  intro m hm hm'
  interval_cases m
  · exact hearly 11 (by decide) (by decide)
  · exact cumulative_middle_of_count_bound (by decide) (by decide) (hmiddle 12 (by decide) (by decide))

set_option exponentiation.threshold 2048 in
/-- The exponent-28 carry bound supplies the initial relative budget for the
comparisons at the next exponents. -/
theorem cumulative_without_predecessor_28_scaled_of_carry_bounds
    (h24 : cumulativeWithoutPredecessor 24 ≤ 2 ^ 777) (hcounts : MiddleCarryCountBounds) :
    64 * (Higman.middleHigmanDenominator 28 * cumulativeWithoutPredecessor 28) ≤
      15 * Higman.middleHigmanNumerator 28 := by
  have hcap := cumulativeWithoutPredecessor_le_middle_carry_cap (m := 28) (by decide) (by decide) h24 hcounts
  have harithmetic :
      64 * (Higman.middleHigmanDenominator 28 * middleCarryExcludedCap 28) ≤
        15 * Higman.middleHigmanNumerator 28 := by
    decide +kernel
  exact (Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left _ hcap)).trans harithmetic

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_29_of_carry_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_29_of_carry_bounds

/-- info: 'Erdos1160.cumulative_without_predecessor_28_scaled_of_carry_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_without_predecessor_28_scaled_of_carry_bounds
