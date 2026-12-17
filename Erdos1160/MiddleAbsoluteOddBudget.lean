module

public import Erdos1160.HigmanMiddleComparatorChecks
public import Erdos1160.MiddleCumulativeBudgets

/-!
# Separating the odd-order allowance in the middle comparisons

A bound measured against the Higman polynomial also bounds the odd-order
contribution measured against the exact ordinary comparator. The remaining
allowance concerns the mixed even orders apart from odd part three.
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

/-- The remaining mixed even orders in the large middle comparison. -/
noncomputable def middleOtherMixedOrderCount (m : ℕ) : ℕ :=
  ∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1 ∧ oddPart n ≠ 3, g n

private theorem middle_other_order_count_le_odd_add_mixed {m : ℕ} (hm : 1 ≤ m) :
    middleOtherOrderCount m ≤ (∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n) + middleOtherMixedOrderCount m := by
  have hpow : 1 < 2 ^ m := Nat.one_lt_pow (by omega : m ≠ 0) (by decide : 1 < 2)
  have hunit : (∑ n ∈ Ico 1 (2 ^ m) with n = 1, g n) = g 1 := by
    have hf : (Ico 1 (2 ^ m)).filter (fun n => n = 1) = {1} := by
      ext n
      simp only [mem_filter, mem_Ico, mem_singleton]
      omega
    rw [hf, sum_singleton]
  rw [middleOtherOrderCount, middleOtherMixedOrderCount, ← hunit]
  simp only [sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  by_cases hn : n = 1
  · subst n
    norm_num [show oddPart 1 = 1 from oddPart_two_pow 0]
  · rcases Nat.even_or_odd n with he | ho
    · simp [hn, he, Nat.not_odd_iff_even.mpr he]
    · simp [hn, ho, Nat.not_even_iff_odd.mpr ho]
      split_ifs <;> omega

/-- An odd-order bound measured against `2 ^ J(m)` fits the corresponding
allowance measured against the exact ordinary comparator. -/
theorem middle_odd_budget_of_higman {m : ℕ} (hm : 28 ≤ m) (hm' : m ≤ 48)
    (h : (1024 : ℝ) * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, (g n : ℝ) ≤ 2 * (2 : ℝ) ^ higmanExponent m) :
    1024 * (middleHigmanDenominator m * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n) ≤
      2 * middleHigmanNumerator m := by
  classical
  let D := middleHigmanDenominator m
  let N := middleHigmanNumerator m
  let O := ∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n
  have hO : (1024 : ℝ) * (O : ℝ) ≤ 2 * (2 : ℝ) ^ higmanExponent m := by
    simpa only [O, Nat.cast_sum] using h
  have hscaled : (1024 : ℝ) * ((D : ℝ) * (O : ℝ)) ≤ 2 * N := by
    calc
      _ = (D : ℝ) * (1024 * (O : ℝ)) := by ring
      _ ≤ (D : ℝ) * (2 * (2 : ℝ) ^ higmanExponent m) :=
        mul_le_mul_of_nonneg_left hO (by positivity)
      _ = 2 * ((D : ℝ) * (2 : ℝ) ^ higmanExponent m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (middle_higman_rpow_le_ratio hm hm') (by norm_num)
  exact_mod_cast hscaled

private theorem middle_other_budget_of_odd_add_mixed {m : ℕ} (hm : 1 ≤ m)
    (hodd : 1024 * (middleHigmanDenominator m * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n) ≤
      2 * middleHigmanNumerator m)
    (hmixed : 1024 * (middleHigmanDenominator m * middleOtherMixedOrderCount m) ≤
      510 * middleHigmanNumerator m) :
    2 * (middleHigmanDenominator m * middleOtherOrderCount m) ≤ middleHigmanNumerator m := by
  have h := Nat.mul_le_mul_left 1024
    (Nat.mul_le_mul_left (middleHigmanDenominator m) (middle_other_order_count_le_odd_add_mixed hm))
  simp only [Nat.mul_add] at h
  omega

/-- The earlier comparisons extend through 48 given the odd allowance,
the odd-part-three estimate, and the remaining mixed even count. -/
theorem finiteCumulative_49_of_odd_and_mixed_budgets (hearly : FiniteCumulative 33)
    (hodd : ∀ m, 33 ≤ m → m ≤ 48 →
      (1024 : ℝ) * ∑ n ∈ Ico 1 (2 ^ m) with Odd n, (g n : ℝ) ≤ 2 * (2 : ℝ) ^ higmanExponent m)
    (hmixed : ∀ m, 33 ≤ m → m ≤ 48 →
      1024 * (middleHigmanDenominator m * middleOtherMixedOrderCount m) ≤
        510 * middleHigmanNumerator m)
    (hthree : ∀ m, 33 ≤ m → m ≤ 48 →
      if m ≤ 41 then
        16 * (middleHigmanDenominator m * middleOddPartThreeCount m) ≤ middleHigmanNumerator m
      else
        8 * middleOddPartThreeCount m ≤ g (2 ^ m) - g (2 ^ (m - 1))) : FiniteCumulative 49 := by
  refine finiteCumulative_49_of_middle_budgets hearly fun m hm hm' => ⟨?_, hthree m hm hm'⟩
  exact middle_other_budget_of_odd_add_mixed (by omega)
    (middle_odd_budget_of_higman (by omega) hm' (hodd m hm hm')) (hmixed m hm hm')

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_49_of_odd_and_mixed_budgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_49_of_odd_and_mixed_budgets
