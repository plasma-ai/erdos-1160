module

public import Erdos1160.CumulativeFifteenToEighteen
import Mathlib.Tactic.IntervalCases

/-! # Substituting certified order counts into a weighted dyadic budget -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

/-- A certified row consumes its excess over the cap. Other orders retain their structural estimates. -/
noncomputable def remainderAfterRows (rows : List (ℕ × ℕ)) (m cap n : ℕ) : ℕ :=
  match rows.lookup n with
  | some t => t - cap
  | none => remainder m cap n

theorem g_le_cap_add_remainderAfterRows {m n : ℕ} (cap : ℕ) (hn : 0 < n) (hm : n ≤ 2 ^ m)
    {rows : List (ℕ × ℕ)} (hrows : ∀ p ∈ rows, g p.1 ≤ p.2) :
    g n ≤ cap + remainderAfterRows rows m cap n := by
  unfold remainderAfterRows
  split
  next t ht =>
    obtain ⟨l, r, he, _⟩ := List.lookup_eq_some_iff.mp ht
    have h := hrows (n, t) (by simp [he])
    change g n ≤ t at h
    omega
  next => exact g_le_cap_add_remainder cap hn hm

theorem cumulative_of_certified_rows {m : ℕ} (hlo : 15 ≤ m) (hhi : m ≤ 18)
    (hp : ∑ n ∈ Ico 1 (2 ^ (m - 2)), g n < g (2 ^ (m - 2)))
    {rows : List (ℕ × ℕ)} (hrows : ∀ p ∈ rows, g p.1 ≤ p.2)
    (hbudget : weightedDyadicHalf (m - 2) (remainderAfterRows rows m (rowCap m)) ≤ remainderBudget m) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  let b := m - 2
  have hm : b + 2 = m := by dsimp [b]; omega
  have hb : 0 < b := by dsimp [b]; omega
  have hg := cumulativeWithoutPredecessor_lt_weightedDyadicHalf hb hp
  rw [hm] at hg
  have hcost : weightedDyadicHalf b g ≤
      3 * 2 ^ b * rowCap m + weightedDyadicHalf b (remainderAfterRows rows m (rowCap m)) := by
    apply weightedDyadicHalf_le_of_rows
    intro n hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    change n < 2 ^ (b + 2) at hu
    exact g_le_cap_add_remainderAfterRows _ ((Nat.zero_lt_succ _).trans_le hl) (hm ▸ hu.le) hrows
  have hpos : 0 < remainderBudget m := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := remainderBudget_values
    interval_cases m <;> omega
  change weightedDyadicHalf b _ ≤ Higman.retainedDyadicGap m - 3 * 2 ^ b * rowCap m at hbudget
  change 0 < Higman.retainedDyadicGap m - 3 * 2 ^ b * rowCap m at hpos
  apply cumulative_lt_of_without_predecessor_lt (by omega)
  exact hg.trans_le ((show weightedDyadicHalf b g ≤ Higman.retainedDyadicGap m by omega).trans
    (Higman.retainedDyadicGap_le (by omega)))

theorem cumulative_fifteen_lt_of_certified_rows {rows : List (ℕ × ℕ)}
    (hrows : ∀ p ∈ rows, g p.1 ≤ p.2)
    (hbudget : weightedDyadicHalf 13 (remainderAfterRows rows 15 (2 ^ 138)) ≤
      142530366221502029519740485956760301250701675113) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) :=
  cumulative_of_certified_rows (by decide) (by decide) cumulative_thirteen_lt_proved hrows
    (remainderBudget_values.1.symm ▸ hbudget)

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_lt_of_certified_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_lt_of_certified_rows
