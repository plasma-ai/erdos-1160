module

public import Erdos1160.FiniteRangeSupportedRows
import all Erdos1160.FiniteRangeTransferSieve

/-! # Weighted class subtotals with certified order counts -/

public section

open Finset

namespace Erdos1160.FiniteRange

private theorem lookup_row_caps (orders : List ℕ) (cap : ℕ → ℕ) (n : ℕ) :
    (orders.map fun a => (a, cap a)).lookup n = if n ∈ orders then some (cap n) else none := by
  induction orders with
  | nil => simp
  | cons a orders ih =>
    by_cases h : n = a
    · subst n
      simp
    · simp [List.lookup, ih, h, beq_eq_false_iff_ne.mpr h]

private theorem remainder_le_class_terms {m n : ℕ}
    (hternary : ∀ t, ternaryBound n = some t → t ≤ rowCap m) :
    remainder m (rowCap m) n ≤
      (if rowCap m < solvableCost m n then gWith (fun G => Group.IsSolvable G) n else 0) +
      (if SeedFourteen.remainingNonsolvable n then gWith (fun G => ¬ Group.IsSolvable G) n else 0) := by
  cases ht : ternaryBound n with
  | some t =>
    simp only [remainder, ht, Nat.sub_eq_zero_of_le (hternary t ht), Nat.zero_le]
  | none =>
    simp only [remainder, ht]
    split
    · exact Nat.zero_le _
    · exact le_rfl

/-- Certified rows pay only their weighted excess. The solvable and nonsolvable
subtotals cover the unpaid support. -/
theorem cumulative_of_class_subtotals_and_rows {m : ℕ} (hlo : 15 ≤ m) (hhi : m ≤ 18)
    (hp : ∑ n ∈ Ico 1 (2 ^ (m - 2)), g n < g (2 ^ (m - 2)))
    {s paid : Finset ℕ} {price : ℕ → ℕ}
    (hpaid : ∀ n ∈ paid, g n ≤ price n)
    (hsupport : ∀ n ∈ dyadicOpenHalf (m - 2), n ∉ s → n ∉ paid → remainder m (rowCap m) n = 0)
    (hternary : ∀ n ∈ dyadicOpenHalf (m - 2) ∩ (s \ paid),
      ∀ t, ternaryBound n = some t → t ≤ rowCap m)
    (hbudget :
      let b := m - 2
      let t := dyadicOpenHalf b ∩ (s \ paid)
      (∑ n ∈ dyadicOpenHalf b ∩ paid, dyadicRowWeight b n * (price n - rowCap m)) +
      (∑ n ∈ t.filter (fun n => rowCap m < solvableCost m n),
        dyadicRowWeight b n * gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ t.filter SeedFourteen.remainingNonsolvable,
        dyadicRowWeight b n * gWith (fun G => ¬ Group.IsSolvable G) n) ≤ remainderBudget m) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let b := m - 2
  let rows := paid.toList.map fun n => (n, price n)
  let t := dyadicOpenHalf b ∩ (s \ paid)
  let f := remainderAfterRows rows m (rowCap m)
  have hrow (n : ℕ) : f n = if n ∈ paid then price n - rowCap m else remainder m (rowCap m) n := by
    unfold f remainderAfterRows rows
    rw [lookup_row_caps]
    by_cases h : n ∈ paid <;> simp [h]
  have hz (n : ℕ) (hn : n ∈ dyadicOpenHalf b) (hs : n ∉ s ∪ paid) : f n = 0 := by
    have hns : n ∉ s := fun h => hs (mem_union_left _ h)
    have hnp : n ∉ paid := fun h => hs (mem_union_right _ h)
    rw [hrow, ite_eq_right hnp, hsupport n hn hns hnp]
  have hyes : (dyadicOpenHalf b ∩ (s ∪ paid)).filter (· ∈ paid) = dyadicOpenHalf b ∩ paid := by
    ext n
    simp only [mem_filter, mem_inter, mem_union]
    tauto
  have hno : (dyadicOpenHalf b ∩ (s ∪ paid)).filter (· ∉ paid) = t := by
    ext n
    simp only [t, mem_filter, mem_inter, mem_union, mem_sdiff]
    tauto
  have hprice : (∑ n ∈ dyadicOpenHalf b ∩ paid, dyadicRowWeight b n * f n) =
      ∑ n ∈ dyadicOpenHalf b ∩ paid, dyadicRowWeight b n * (price n - rowCap m) := by
    apply sum_congr rfl
    intro n hn
    rw [hrow, ite_eq_left (mem_inter.mp hn).2]
  have hclasses : (∑ n ∈ t, dyadicRowWeight b n * f n) ≤
      (∑ n ∈ t.filter (fun n => rowCap m < solvableCost m n),
        dyadicRowWeight b n * gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ t.filter SeedFourteen.remainingNonsolvable,
        dyadicRowWeight b n * gWith (fun G => ¬ Group.IsSolvable G) n) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    rw [hrow, ite_eq_right (mem_sdiff.mp (mem_inter.mp hn).2).2]
    simpa only [Nat.mul_add, mul_ite, mul_zero] using
      Nat.mul_le_mul_left (dyadicRowWeight b n) (remainder_le_class_terms (hternary n hn))
  apply cumulative_of_certified_rows hlo hhi hp (rows := rows)
  · intro p hp
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp
    exact hpaid n (mem_toList.mp hn)
  change weightedDyadicHalf b f ≤ _
  rw [weightedDyadicHalf_eq_sum_on_support hz,
    ← sum_filter_add_sum_filter_not _ (· ∈ paid), hyes, hno, hprice]
  exact (Nat.add_le_add_left hclasses _).trans (by simpa only [b, t, add_assoc] using hbudget)

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.cumulative_of_class_subtotals_and_rows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_of_class_subtotals_and_rows
