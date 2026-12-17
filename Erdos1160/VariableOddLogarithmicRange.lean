module

public import Erdos1160.VariableOddPartSolution
public import Erdos1160.BoundedOddPartVanishing

import Erdos1160.OddParts

/-! # A common logarithmic range for the variable odd-part estimates -/

public section

open Filter Finset

namespace Erdos1160

/-- Every sufficiently large odd part in this common range satisfies one of the two order budgets. -/
theorem variableOddOrder_of_logarithmic_budget {m n : ℕ} (hn : 0 < n) (hnm : n < 2 ^ m)
    (hlog : 165 ≤ (oddPart n).log2) (hbudget : 256 * oddPart n ≤ (m - 1) * (oddPart n).log2) :
    VariableOddOrder m n := by
  let a := n.factorization 2
  let q := oddPart n
  let t := m - (a + 1)
  have hodd := odd_oddPart hn.ne'
  have hbelow : a + q.log2 < m := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    rw [pow_add]
    exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hodd.pos.ne')).trans_eq
      (two_pow_mul_oddPart n)).trans_lt hnm
  have ht : q.log2 ≤ t := by dsimp [t]; omega
  have hm : m - 1 = a + t := by dsimp [t]; omega
  have hq : 256 * q ≤ (a + t) * t := by
    rw [← hm]
    exact hbudget.trans (Nat.mul_le_mul_left _ ht)
  by_cases hta : t ≤ a
  · apply Or.inl
    change VariableOddCoreRange a q t
    have hm' : (a + t) * t ≤ 2 * (a * t) := by
      exact (Nat.mul_le_mul_right t (show a + t ≤ 2 * a by omega)).trans_eq (by ring)
    exact ⟨hlog.trans ht, hta, by omega⟩
  · apply Or.inr
    change a < t ∧ 128 * q ≤ t ^ 2
    have hm' : (a + t) * t ≤ 2 * t ^ 2 := by
      exact (Nat.mul_le_mul_right t (show a + t ≤ 2 * t by omega)).trans_eq (by ring)
    exact ⟨by omega, by omega⟩

open Classical in
/-- Relative mass vanishes for all odd parts up to the common logarithmic budget. -/
theorem eventually_mul_sum_logarithmic_odd_part_le {M C : ℕ} (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with
      33 ≤ oddPart n ∧ 256 * oddPart n ≤ (m - 1) * (oddPart n).log2, g n) ≤ g (2 ^ m) := by
  filter_upwards [eventually_mul_sum_bounded_odd_part_le hpower (2 ^ 165) (2 * L),
    eventually_mul_sum_variable_odd_le hpower (2 * L)] with m hb hv
  let I := Ico 1 (2 ^ m)
  let S := I.filter fun n => 33 ≤ oddPart n ∧ 256 * oddPart n ≤ (m - 1) * (oddPart n).log2
  let P (n : ℕ) := oddPart n ≤ 2 ^ 165
  have hA : S.filter P ⊆ I.filter (fun n => 33 ≤ oddPart n ∧ oddPart n ≤ 2 ^ 165) := by
    intro n hn
    obtain ⟨hn, hP⟩ := mem_filter.mp hn
    obtain ⟨hI, h33, _⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hI, h33, hP⟩
  have hB : S.filter (fun n => ¬ P n) ⊆ I.filter (VariableOddOrder m) := by
    intro n hn
    obtain ⟨hn, hP⟩ := mem_filter.mp hn
    obtain ⟨hI, _, hbudget⟩ := mem_filter.mp hn
    obtain ⟨hnpos, hnm⟩ := mem_Ico.mp hI
    have hq : 2 ^ 165 < oddPart n := lt_of_not_ge hP
    have hlog := (Nat.le_log2 (show oddPart n ≠ 0 by omega)).mpr hq.le
    exact mem_filter.mpr ⟨hI, variableOddOrder_of_logarithmic_budget (by omega) hnm hlog hbudget⟩
  have ha := (Nat.mul_le_mul_left (2 * L) (sum_le_sum_of_subset hA (f := g))).trans hb
  have hc := (Nat.mul_le_mul_left (2 * L) (sum_le_sum_of_subset hB (f := g))).trans hv
  change L * (∑ n ∈ S, g n) ≤ g (2 ^ m)
  rw [← sum_filter_add_sum_filter_not S P g, Nat.mul_add]
  rw [Nat.mul_assoc] at ha hc
  exact (show ∀ x y z : ℕ, 2 * x ≤ z → 2 * y ≤ z → x + y ≤ z by omega) _ _ _ ha hc

end Erdos1160

/-- info: 'Erdos1160.eventually_mul_sum_logarithmic_odd_part_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_logarithmic_odd_part_le
