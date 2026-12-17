module

public import Erdos1160.FiniteRangeClassSubtotals
import Erdos1160.CumulativeFourteen
import all Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.TernaryCenterRecurrence

/-! # Fixed order counts in the exponent-sixteen budget -/

public section

open Finset

namespace Erdos1160.FiniteRange

/-- The center-count recurrence gives this exact bound before rounding to a power of two. -/
theorem order59049_count_le : g 59049 ≤ 18886274231154905468198718993110861519833925654010525019770 := by
  have h₉ : g 19683 ≤ 41943036346774580832347809711033581424185 :=
    TernaryCenter.bound_step (a := 4) (u := 6561) (by decide +kernel) (by decide +kernel)
      Order6561.order6561_count_le (by decide +kernel)
  exact TernaryCenter.bound_step (a := 5) (u := 19683) (by decide +kernel) (by decide +kernel)
    h₉ (by decide +kernel)

/-- Charge the carry three times and the pure ternary order once. -/
theorem cumulative_sixteen_lt_of_carry_and_class_subtotals {s : Finset ℕ} {c : ℕ}
    (hc : g 49152 ≤ c)
    (hs : ∀ n ∈ dyadicOpenHalf 14, n ∉ s → n ≠ 49152 → n ≠ 59049 → remainder 16 (2 ^ 178) n = 0)
    (hbudget :
      let t := dyadicOpenHalf 14 ∩ (s \ {49152, 59049})
      (3 * (c - 2 ^ 178) + (18886274231154905468198718993110861519833925654010525019770 - 2 ^ 178)) +
      (∑ n ∈ t.filter (fun n => 2 ^ 178 < solvableCost 16 n),
        dyadicRowWeight 14 n * gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ t.filter SeedFourteen.remainingNonsolvable,
        dyadicRowWeight 14 n * gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      278131946353248915294171469627115073615640019025692994996755) :
    ∑ n ∈ Ico 1 (2 ^ 16), g n < g (2 ^ 16) := by
  let paid : Finset ℕ := {49152, 59049}
  let price (n : ℕ) := if n = 49152 then c else 18886274231154905468198718993110861519833925654010525019770
  have hpaid : ∀ n ∈ paid, g n ≤ price n := by
    intro n hn
    simp only [paid, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl
    · simpa only [price, ite_eq_left rfl] using hc
    · simpa only [price, ite_eq_right (by decide : (59049 : ℕ) ≠ 49152)] using order59049_count_le
  have hsubset : paid ⊆ dyadicOpenHalf 14 := by
    intro n hn
    simp only [paid, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl <;> decide +kernel
  have hweight : (∑ n ∈ dyadicOpenHalf 14 ∩ paid, dyadicRowWeight 14 n * (price n - rowCap 16)) =
      3 * (c - 2 ^ 178) + (18886274231154905468198718993110861519833925654010525019770 - 2 ^ 178) := by
    rw [inter_eq_right.mpr hsubset, show paid = {49152, 59049} from rfl,
      sum_insert (by decide +kernel), sum_singleton]
    rw [show dyadicRowWeight 14 49152 = 3 by decide +kernel,
      show dyadicRowWeight 14 59049 = 1 by decide +kernel]
    simp only [price, ite_eq_left rfl, ite_eq_right (by decide : (59049 : ℕ) ≠ 49152), one_mul]
    rfl
  refine cumulative_of_class_subtotals_and_rows (m := 16) (by decide) (by decide)
    cumulative_fourteen_lt_proved (s := s) hpaid ?_ ?_ ?_
  · intro n hn hns hnp
    simp only [paid, mem_insert, mem_singleton, not_or] at hnp
    exact hs n hn hns hnp.1 hnp.2
  · intro n hn t ht
    obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_inter.mp hn).1
    change 32769 ≤ n at hl
    change n < 65536 at hu
    have h9 : n ≠ 19683 := by omega
    have h11 : n ≠ 177147 := by omega
    have hnp := (mem_sdiff.mp (mem_inter.mp hn).2).2
    simp only [paid, mem_insert, mem_singleton, not_or] at hnp
    simp [ternaryBound, h9, hnp.2, h11] at ht
  · dsimp only
    rw [hweight, remainderBudget_values.2.1]
    exact hbudget

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.order59049_count_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.order59049_count_le

/-- info: 'Erdos1160.FiniteRange.cumulative_sixteen_lt_of_carry_and_class_subtotals' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_sixteen_lt_of_carry_and_class_subtotals
