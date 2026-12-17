module

public import Erdos1160.CumulativePredecessor
public import Erdos1160.HigmanDisjointCount
public import Erdos1160.Hypotheses
public import Erdos1160.MiddleCumulativeRows

/-!
# Comparison from the middle count budgets

The integer comparisons are independent of the group-theoretic bounds
that supply the upper budgets. This module records those bounds as
hypotheses and compares them with the disjoint Higman families.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- At each exponent from 12 to 28, the cumulative sum without the largest smaller power of two
is at most the row budget. -/
def MiddleCumulativeCountBounds : Prop :=
  ∀ m, 12 ≤ m → m ≤ 28 → cumulativeWithoutPredecessor m ≤ (middleCumulativeRow m).upper

/-- The group count budget at this exponent gives the strict comparison. -/
theorem cumulative_middle_of_count_bound {m : ℕ} (hm : 12 ≤ m) (hm' : m ≤ 28)
    (hcount : cumulativeWithoutPredecessor m ≤ (middleCumulativeRow m).upper) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let row := middleCumulativeRow m
  have hbudget := middleCumulativeRow_arithmetic m (by omega) hm
  obtain ⟨hd, hk, harithmetic⟩ := hbudget
  have hpos : 0 < row.d + row.k := by
    change row.d + row.k = m at hd
    omega
  have hgap := Higman.lt_disjoint_higman_gap_of_certificate row.d row.k row.upper hpos hk harithmetic
  change row.d + row.k = m at hd
  rw [hd] at hgap
  exact cumulative_lt_of_without_predecessor_lt (by omega) (hcount.trans_lt hgap)

/-- The early nonpower subtotal and the largest older dyadic count suffice
to supply the count budget for each exponent from 12 to 17. -/
theorem middle_count_budget_of_early_split {m : ℕ} (hm : 12 ≤ m) (hm' : m ≤ 17)
    (hnonpower : ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n ≤ (earlyMiddleCountBudget m).1)
    (holder : g (2 ^ (m - 2)) ≤ (earlyMiddleCountBudget m).2) :
    cumulativeWithoutPredecessor m ≤ (middleCumulativeRow m).upper := by
  calc
    _ ≤ (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n) + (m - 1) * g (2 ^ (m - 2)) :=
      cumulativeWithoutPredecessor_le_nonpower_add (by omega)
    _ ≤ (earlyMiddleCountBudget m).1 + (m - 1) * (earlyMiddleCountBudget m).2 :=
      Nat.add_le_add hnonpower (Nat.mul_le_mul_left _ holder)
    _ = _ := earlyMiddleCountBudget_combine m (by omega) hm

/-- At exponent 12 Horn's table supplies the older dyadic estimate.
The remaining count input is the nonpower subtotal. -/
theorem twelve_count_budget_of_nonpower_bound (hhorn : HornCounts)
    (hnonpower : ∑ n ∈ Ico 1 (2 ^ 12) with oddPart n ≠ 1, g n ≤ (earlyMiddleCountBudget 12).1) :
    cumulativeWithoutPredecessor 12 ≤ (middleCumulativeRow 12).upper := by
  refine middle_count_budget_of_early_split (m := 12) (by decide) (by decide) hnonpower ?_
  change g 1024 ≤ (earlyMiddleCountBudget 12).2
  rw [hhorn 1024 (by decide) (by decide)]
  decide +kernel

/-- The exponent-12 nonpower subtotal suffices for the strict comparison,
using Horn's count at 1024. -/
theorem cumulative_twelve_of_nonpower_bound (hhorn : HornCounts)
    (hnonpower : ∑ n ∈ Ico 1 (2 ^ 12) with oddPart n ≠ 1, g n ≤ (earlyMiddleCountBudget 12).1) :
    ∑ n ∈ Ico 1 (2 ^ 12), g n < g (2 ^ 12) :=
  cumulative_middle_of_count_bound (by decide) (by decide) (twelve_count_budget_of_nonpower_bound hhorn hnonpower)

/-- The comparison at 11 and the row count budgets cover the finite
cumulative input through exponent 28. -/
theorem finiteCumulative_29_of_count_bounds (hearly : FiniteCumulative 12)
    (hcounts : MiddleCumulativeCountBounds) : FiniteCumulative 29 := by
  intro m hm11 hm29
  by_cases hm : 12 ≤ m
  · exact cumulative_middle_of_count_bound hm (by omega) (hcounts m hm (by omega))
  · exact hearly m hm11 (by omega)

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_29_of_count_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_29_of_count_bounds
