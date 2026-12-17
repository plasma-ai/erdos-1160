module

public import Erdos1160.CumulativeEleven
public import Erdos1160.CumulativeTwentyNineToThirtyTwo
public import Erdos1160.EarlyCumulativeBudgets
public import Erdos1160.FiniteOddOrders
public import Erdos1160.MiddleAbsoluteOddBudget
public import Erdos1160.MiddleCumulativeCarryComparison

/-!
# The finite cumulative range

The numerical comparisons, direct-product reserve, and dyadic charge
are proved in Lean. The following inputs record the remaining group
counts needed by the corresponding rows.
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

/-- The remaining group count bounds for the central finite range. -/
structure MiddleCountBounds : Prop where
  hornUpperSubtotal : ∑ n ∈ Ico 1025 2048, g n ≤ 411411299
  twelveNonpowers : ∑ n ∈ Ico 1 (2 ^ 12) with oddPart n ≠ 1, g n ≤ (earlyMiddleCountBudget 12).1
  earlierRows : ∀ m, 13 ≤ m → m ≤ 24 → cumulativeWithoutPredecessor m ≤ (middleCumulativeRow m).upper
  upperIntervals : MiddleCarryCountBounds
  threeTwentyNineToThirtyTwo : ∀ m, 29 ≤ m → m ≤ 32 →
    32 * (middleHigmanDenominator m * g (3 * 2 ^ (m - 2))) ≤ middleHigmanNumerator m
  nonsolvableTwentyNineToThirtyTwo : ∀ m, 29 ≤ m → m ≤ 32 →
    32 * (middleHigmanDenominator m *
      (∑ n ∈ Ico 1 (2 ^ m), gWith (fun G => ¬ Group.IsSolvable G) n)) ≤ middleHigmanNumerator m
  otherSolvableTwentyNineToThirtyTwo : ∀ m, 29 ≤ m → m ≤ 32 →
    128 * (middleHigmanDenominator m *
      (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1 ∧ oddPart n ≠ 3,
        gWith (fun G => Group.IsSolvable G) n)) ≤ middleHigmanNumerator m
  otherMixedThirtyThreeToFortyEight : ∀ m, 33 ≤ m → m ≤ 48 →
    1024 * (middleHigmanDenominator m * middleOtherMixedOrderCount m) ≤ 510 * middleHigmanNumerator m
  threeThirtyThreeToFortyEight : ∀ m, 33 ≤ m → m ≤ 48 →
    if m ≤ 41 then
      16 * (middleHigmanDenominator m * middleOddPartThreeCount m) ≤ middleHigmanNumerator m
    else
      8 * middleOddPartThreeCount m ≤ g (2 ^ m) - g (2 ^ (m - 1))

/-- Comparisons at exponents eleven and twelve and the remaining middle
count bounds give the strict comparison through exponent 48. -/
theorem finiteCumulative_49_of_seed_and_middle_bounds {T : ℕ} (hT : 48 ≤ T)
    (hearly : FiniteCumulative 13) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBoundBelow T)
    (hearlier : ∀ m, 13 ≤ m → m ≤ 24 → cumulativeWithoutPredecessor m ≤ (middleCumulativeRow m).upper)
    (hintervals : MiddleCarryCountBounds)
    (hthree : ∀ m, 29 ≤ m → m ≤ 32 →
      32 * (middleHigmanDenominator m * g (3 * 2 ^ (m - 2))) ≤ middleHigmanNumerator m)
    (hnonsolvable : ∀ m, 29 ≤ m → m ≤ 32 →
      32 * (middleHigmanDenominator m *
        (∑ n ∈ Ico 1 (2 ^ m), gWith (fun G => ¬ Group.IsSolvable G) n)) ≤ middleHigmanNumerator m)
    (hsolvable : ∀ m, 29 ≤ m → m ≤ 32 →
      128 * (middleHigmanDenominator m *
        (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1 ∧ oddPart n ≠ 3,
          gWith (fun G => Group.IsSolvable G) n)) ≤ middleHigmanNumerator m)
    (hotherMixed : ∀ m, 33 ≤ m → m ≤ 48 →
      1024 * (middleHigmanDenominator m * middleOtherMixedOrderCount m) ≤ 510 * middleHigmanNumerator m)
    (hmixedThree : ∀ m, 33 ≤ m → m ≤ 48 →
      if m ≤ 41 then
        16 * (middleHigmanDenominator m * middleOddPartThreeCount m) ≤ middleHigmanNumerator m
      else
        8 * middleOddPartThreeCount m ≤ g (2 ^ m) - g (2 ^ (m - 1))) : FiniteCumulative 49 := by
  have h29 := finiteCumulative_29_of_carry_seed hearly hearlier hintervals
  have h28 := cumulative_without_predecessor_28_scaled_of_carry_bounds
    (hearlier 24 (by decide) (by decide)) hintervals
  have hmiddle := cumulative_29_to_32_of_bounds h28 hthree
    (fun m hm hm' => upperHalfWithoutTriplePower_budget m (by
      have ho := middle_odd_budget_of_higman (by omega : 28 ≤ m) (by omega : m ≤ 48)
        (odd_orders_bound_higman_of_finite_envelope (by omega : 27 ≤ m) (by omega : m ≤ T) hpowers hodd)
      omega) (hnonsolvable m hm hm') (hsolvable m hm hm'))
  have h33 : FiniteCumulative 33 := by
    intro m hm11 hm33
    by_cases hm29 : 29 ≤ m
    · exact hmiddle m hm29 (by omega)
    · exact h29 m hm11 (by omega)
  exact finiteCumulative_49_of_odd_and_mixed_budgets h33
    (fun m hm hm' => odd_orders_bound_higman_of_finite_envelope
      (by omega : 27 ≤ m) (hm'.trans hT) hpowers hodd)
    hotherMixed hmixedThree

/-- The early seed and the finite odd envelope give the central comparison. -/
theorem finiteCumulative_49_of_finite_odd_envelope_and_seed {T : ℕ} (hT : 48 ≤ T)
    (hearly : FiniteCumulative 13) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBoundBelow T) (h : MiddleCountBounds) : FiniteCumulative 49 :=
  finiteCumulative_49_of_seed_and_middle_bounds hT hearly hpowers hodd h.earlierRows h.upperIntervals
    h.threeTwentyNineToThirtyTwo h.nonsolvableTwentyNineToThirtyTwo h.otherSolvableTwentyNineToThirtyTwo
    h.otherMixedThirtyThreeToFortyEight h.threeThirtyThreeToFortyEight

/-- The central count budgets only require the odd envelope through exponent 48. -/
theorem finiteCumulative_49_of_finite_odd_envelope {T : ℕ} (hT : 48 ≤ T)
    (hhorn : HornCounts) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBoundBelow T) (h : MiddleCountBounds) : FiniteCumulative 49 :=
  finiteCumulative_49_of_finite_odd_envelope_and_seed hT
    (finiteCumulative_thirteen_of_early_comparisons (cumulative_eleven_of_horn hhorn h.hornUpperSubtotal)
      (cumulative_twelve_of_nonpower_bound hhorn h.twelveNonpowers)) hpowers hodd h

/-- The first two strict comparisons and the central and odd-order count
budgets supply the finite cumulative input through exponent 48. -/
theorem finiteCumulative_49_of_seed_and_count_bounds (hearly : FiniteCumulative 13)
    (hpowers : OddPrimePowerHigmanBound) (hodd : MixedOddOrderCountBound)
    (h : MiddleCountBounds) : FiniteCumulative 49 :=
  finiteCumulative_49_of_finite_odd_envelope_and_seed (T := 48) le_rfl hearly hpowers
    (fun n hn _ => hodd n hn) h

/-- The central count budgets and the two odd-order count envelopes
supply the finite cumulative input through exponent 48. -/
theorem finiteCumulative_49_of_count_budgets (hhorn : HornCounts) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBound) (h : MiddleCountBounds) : FiniteCumulative 49 :=
  finiteCumulative_49_of_seed_and_count_bounds
    (finiteCumulative_thirteen_of_early_comparisons (cumulative_eleven_of_horn hhorn h.hornUpperSubtotal)
      (cumulative_twelve_of_nonpower_bound hhorn h.twelveNonpowers)) hpowers hodd h

/-- The two recorded subtotals supply the early finite seed. -/
theorem middle_cumulative_seed_of_count_bounds (h : MiddleCountBounds) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_early_comparisons
    (cumulative_eleven_of_upper_subtotal (h.hornUpperSubtotal.trans (by decide)))
    (cumulative_twelve_of_early_nonpower_bound (h.twelveNonpowers.trans (by decide)))

/-- The group count budgets supply all finite cumulative comparisons from 11 through 330. -/
theorem finiteCumulative_331_of_ternary_remainder_and_count_bounds
    (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCounts)
    (hlate : FiniteMixedEvenResidualBound) : FiniteCumulative 331 := by
  have hpowers : OddPrimePowerHigmanBound := oddPrimePowerHigmanBound_of_ternary_remainder hternary
  exact finiteCumulative_331_of_prime_power_budget
    (finiteCumulative_49_of_seed_and_count_bounds (middle_cumulative_seed_of_count_bounds hmid) hpowers hodd hmid)
    hU hpowers hodd hlate

/-- The uniform prime-power count gives the early range through exponent 48. -/
theorem finiteCumulative_49_of_count_bounds (hhorn : HornCounts) (hpowers : OddPrimePowerCountBound)
    (hodd : MixedOddOrderCountBound) (h : MiddleCountBounds) : FiniteCumulative 49 :=
  finiteCumulative_49_of_count_budgets hhorn hpowers.toHigmanBound hodd h

/-- The central and later count estimates give the full finite cumulative
input used by the unrestricted comparison at cutoff 331. -/
theorem finiteCumulative_331_of_count_bounds (hhorn : HornCounts)
    (hpowers : OddPrimePowerCountBound) (hodd : MixedOddOrderCountBound) (hmid : MiddleCountBounds)
    (hU : TwoGroupCounts) (hlate : FiniteMixedEvenResidualBound) : FiniteCumulative 331 :=
  finiteCumulative_331_of_count_envelopes (finiteCumulative_49_of_count_bounds hhorn hpowers hodd hmid)
    hU hpowers hodd hlate

/-- The prime-power input to the finite range reduces to the exceptional ternary counts. -/
theorem finiteCumulative_331_of_ternary_remainder (hhorn : HornCounts)
    (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCounts)
    (hlate : FiniteMixedEvenResidualBound) : FiniteCumulative 331 := by
  have hpowers : OddPrimePowerHigmanBound := oddPrimePowerHigmanBound_of_ternary_remainder hternary
  exact finiteCumulative_331_of_prime_power_budget
    (finiteCumulative_49_of_count_budgets hhorn hpowers hodd hmid) hU hpowers hodd hlate

/-- The finite range uses the exceptional ternary counts and the quarter-bit table below
the effective power cutoff. -/
theorem finiteCumulative_331_of_ternary_remainder_and_truncated_power_table {M C : ℕ}
    (hhorn : HornCounts) (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hpower : PowerUpperBound M C)
    (hC : 64 * C * max 49 M < 2 ^ (max 49 M - 1)) (hU : TwoGroupCountsBelow (M - 1))
    (hlate : FiniteMixedEvenResidualBound) : FiniteCumulative 331 := by
  have hpowers : OddPrimePowerHigmanBound := oddPrimePowerHigmanBound_of_ternary_remainder hternary
  exact finiteCumulative_331_of_truncated_power_table
    (finiteCumulative_49_of_count_budgets hhorn hpowers hodd hmid) hpower hC hU hpowers hodd hlate

/-- The early strict comparisons and the count bounds cover exponents seven through 330. -/
theorem cumulative_before_331_of_early_comparisons_and_count_bounds
    (hearly : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCounts)
    (hlate : FiniteMixedEvenResidualBound) :
    ∀ m, 7 ≤ m → m < 331 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  intro m hm hm'
  by_cases h10 : m ≤ 10
  · exact hearly m hm h10
  · exact finiteCumulative_331_of_ternary_remainder_and_count_bounds hternary hodd hmid hU hlate m (by omega) hm'

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_331_of_ternary_remainder_and_count_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_331_of_ternary_remainder_and_count_bounds

/-- info: 'Erdos1160.finiteCumulative_331_of_count_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_331_of_count_bounds

/-- info: 'Erdos1160.finiteCumulative_331_of_ternary_remainder_and_truncated_power_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_331_of_ternary_remainder_and_truncated_power_table

/-- info: 'Erdos1160.finiteCumulative_49_of_seed_and_middle_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_49_of_seed_and_middle_bounds
