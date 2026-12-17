module

public import Erdos1160.FiniteRangeTransferSieve
public import Erdos1160.UpperHalfCumulativeCarry
import Erdos1160.CumulativeThirteen
import Mathlib.Tactic.IntervalCases

/-! # Weighted residual budgets at cumulative exponents fifteen through eighteen -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

/-- The charge set aside for each upper-half order before bounding the surviving classes. -/
def rowCap (m : ℕ) : ℕ := 2 ^ (match m with
  | 15 => 138
  | 16 => 178
  | 17 => 222
  | 18 => 274
  | _ => 0)

/-- The remaining allowance after the constant row charge. -/
def remainderBudget (m : ℕ) : ℕ :=
  Higman.retainedDyadicGap m - 3 * 2 ^ (m - 2) * rowCap m

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
theorem remainderBudget_values :
    remainderBudget 15 = 142530366221502029519740485956760301250701675113 ∧
    remainderBudget 16 = 278131946353248915294171469627115073615640019025692994996755 ∧
    remainderBudget 17 = 11073018219843990598010131827984764102671871923626278855766445816391391186 ∧
    remainderBudget 18 = 94524354060212786588317495145068284790270153960059997599546480457943396799041887741203820 := by
  decide +kernel

/-- The surviving class counts, weighted by their multiplicities in the upper-half carry. -/
def WeightedRemainderBound (m : ℕ) : Prop :=
  weightedDyadicHalf (m - 2) (remainder m (rowCap m)) ≤ remainderBudget m

theorem cumulative_of_weighted_remainder {m : ℕ} (hlo : 15 ≤ m) (hhi : m ≤ 18)
    (hp : ∑ n ∈ Ico 1 (2 ^ (m - 2)), g n < g (2 ^ (m - 2))) (hr : WeightedRemainderBound m) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let b := m - 2
  have hm : b + 2 = m := by dsimp [b]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hg := cumulativeWithoutPredecessor_lt_weightedDyadicHalf hb hp
  rw [hm] at hg
  have hrows : weightedDyadicHalf b g ≤ 3 * 2 ^ b * rowCap m + weightedDyadicHalf b (remainder m (rowCap m)) := by
    apply weightedDyadicHalf_le_of_rows
    intro n hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    change n < 2 ^ (b + 2) at hu
    rw [hm] at hu
    exact g_le_cap_add_remainder _ ((Nat.zero_lt_succ _).trans_le hl) hu.le
  have hpos : 0 < remainderBudget m := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := remainderBudget_values
    interval_cases m <;> omega
  unfold WeightedRemainderBound at hr
  unfold remainderBudget at hr hpos
  change weightedDyadicHalf b (remainder m (rowCap m)) ≤ Higman.retainedDyadicGap m - 3 * 2 ^ b * rowCap m at hr
  change 0 < Higman.retainedDyadicGap m - 3 * 2 ^ b * rowCap m at hpos
  apply cumulative_lt_of_without_predecessor_lt (by omega)
  apply lt_of_lt_of_le hg
  exact (show weightedDyadicHalf b g ≤ Higman.retainedDyadicGap m by omega).trans (Higman.retainedDyadicGap_le (by omega))

theorem cumulative_fifteen_lt_of_weighted_remainder (hr : WeightedRemainderBound 15) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) :=
  cumulative_of_weighted_remainder (by decide) (by decide) cumulative_thirteen_lt_proved hr

theorem finiteCumulative_nineteen_of_weighted_remainders (hseed : FiniteCumulative 15)
    (hr : ∀ m, 15 ≤ m → m ≤ 18 → WeightedRemainderBound m) : FiniteCumulative 19 := by
  intro m hlo hhi
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hlt : m < 15
    · exact hseed m hlo hlt
    · apply cumulative_of_weighted_remainder (by omega) (by omega) _ (hr m (by omega) (by omega))
      exact ih (m - 2) (by omega) (by omega) (by omega)

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.finiteCumulative_nineteen_of_weighted_remainders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.finiteCumulative_nineteen_of_weighted_remainders
