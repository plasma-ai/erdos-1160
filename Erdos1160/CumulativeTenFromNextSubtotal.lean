module

public import Erdos1160.MiddleRangeAssembly

/-!
# Bounding the exponent-ten prefix by the next upper-half subtotal

Within each dyadic interval the doubling map is injective. Its image
bounds the interval count by the count in the next dyadic interval.
The injection into order 1536 also bounds the dyadic contribution
when carrying a preceding subtotal into the exponent-eleven comparison.
-/

@[expose] public section

open Finset

namespace Erdos1160

private noncomputable def dyadicIntervalCount (a : ℕ) : ℕ :=
  ∑ n ∈ Ico (2 ^ a + 1) (2 ^ (a + 1)), g n

private theorem dyadicIntervalCount_mono : Monotone dyadicIntervalCount := by
  apply monotone_nat_of_le_succ
  intro a
  let S := Ico (2 ^ a + 1) (2 ^ (a + 1))
  let f (n : ℕ) := 2 * n
  have hsub : S.image f ⊆ Ico (2 ^ (a + 1) + 1) (2 ^ (a + 1 + 1)) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    obtain ⟨hle, hlt⟩ := mem_Ico.mp hk
    simp only [f, mem_Ico]
    rw [pow_succ' 2 (a + 1), pow_succ' 2 a] at *
    omega
  calc
    _ ≤ ∑ n ∈ S, g (f n) := sum_le_sum fun n _ => g_le_g_two_mul n
    _ = ∑ n ∈ S.image f, g n := (sum_image fun n _ k _ h => by dsimp [f] at h; omega).symm
    _ ≤ _ := sum_le_sum_of_subset hsub

private theorem cumulative_eq_sum_dyadic_intervals (a : ℕ) :
    (∑ n ∈ Ico 1 (2 ^ a), g n) = ∑ k ∈ range a, (g (2 ^ k) + dyadicIntervalCount k) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hlt : (2 : ℕ) ^ a < 2 ^ (a + 1) :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
    rw [← sum_Ico_consecutive g Nat.one_le_two_pow hlt.le, ih, sum_range_succ]
    rw [sum_eq_sum_Ico_succ_bot hlt g]
    rfl

set_option maxRecDepth 10000 in
private theorem cumulative_ten_le_next_upper_half :
    (∑ n ∈ Ico 1 (2 ^ 10), g n) ≤ 20 * dyadicIntervalCount 10 := by
  have hdyadic : g (2 ^ 9) ≤ dyadicIntervalCount 10 := by
    have hthree := two_mul_g_two_pow_le_g_three_mul_two_pow (a := 9) (by decide)
    have hmem : 3 * 2 ^ 9 ∈ Ico (2 ^ 10 + 1) (2 ^ 11) := by decide
    exact (show g (2 ^ 9) ≤ g (3 * 2 ^ 9) by omega).trans (single_le_sum (fun _ _ => Nat.zero_le _) hmem)
  rw [cumulative_eq_sum_dyadic_intervals]
  calc
    _ ≤ ∑ _k ∈ range 10, (dyadicIntervalCount 10 + dyadicIntervalCount 10) := by
      apply sum_le_sum
      intro k hk
      have hlt := mem_range.mp hk
      exact Nat.add_le_add ((g_pow_mono (show k ≤ 9 by omega)).trans hdyadic)
        (dyadicIntervalCount_mono hlt.le)
    _ = _ := by
      rw [sum_const, Nat.nsmul_eq_mul, card_range, ← two_mul, ← mul_assoc]
      rfl

set_option maxRecDepth 10000 in
/-- The exponent-eleven upper-half count also covers the exponent-ten strict comparison. -/
theorem cumulative_ten_of_next_upper_subtotal
    (hupper : ∑ n ∈ Ico 1025 2048, g n ≤ 2379751685) :
    ∑ n ∈ Ico 1 (2 ^ 10), g n < g (2 ^ 10) := by
  apply cumulative_of_early_count_bound (by decide) (by decide)
  calc
    _ ≤ ∑ n ∈ Ico 1 (2 ^ 10), g n := by
      rw [cumulative_eq_without_predecessor_add (by decide)]
      exact Nat.le_add_right _ _
    _ ≤ 20 * dyadicIntervalCount 10 := cumulative_ten_le_next_upper_half
    _ ≤ 20 * 2379751685 := Nat.mul_le_mul_left _ hupper
    _ ≤ _ := by decide +kernel

set_option maxRecDepth 10000 in
/-- The preceding excluded subtotal and two upper bounds give the exponent-eleven comparison. -/
theorem cumulative_eleven_of_predecessor_and_upper_bounds {A B C : ℕ}
    (hprefix : cumulativeWithoutPredecessor 10 ≤ A) (h1536 : g 1536 ≤ B)
    (hother : ∑ n ∈ (Ico 1025 2048).erase 1536, g n ≤ C)
    (hbudget : 2 * A + 3 * B + 2 * C ≤ 2 * (earlyCumulativeRow 11).upper) :
    ∑ n ∈ Ico 1 (2 ^ 11), g n < g (2 ^ 11) := by
  apply cumulative_of_early_count_bound (by decide) (by decide)
  have hrestore : 2 * g 512 ≤ g 1536 := two_mul_g_two_pow_le_g_three_mul_two_pow (a := 9) (by decide)
  have hupper := sum_erase_add (Ico 1025 2048) g (by decide : 1536 ∈ Ico 1025 2048)
  have hsplit := cumulativeWithoutPredecessor_succ (m := 10) (by decide)
  change cumulativeWithoutPredecessor 11 = cumulativeWithoutPredecessor 10 + g 512 +
    ∑ n ∈ Ico 1025 2048, g n at hsplit
  omega

/-- With the two loose upper bounds, a coarse preceding subtotal suffices at exponent eleven. -/
theorem cumulative_eleven_of_loose_count_bounds
    (hprefix : cumulativeWithoutPredecessor 10 ≤ 164515763598358)
    (h1536 : g 1536 ≤ 2 ^ 49) (hother : ∑ n ∈ (Ico 1025 2048).erase 1536, g n ≤ 2 ^ 49) :
    ∑ n ∈ Ico 1 (2 ^ 11), g n < g (2 ^ 11) :=
  cumulative_eleven_of_predecessor_and_upper_bounds hprefix h1536 hother (by decide +kernel)

/-- With the central count bounds, it suffices to supply the comparisons at seven through nine. -/
theorem cumulative_before_331_of_first_three_and_count_bounds
    (hearly : ∀ m, 7 ≤ m → m ≤ 9 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCounts)
    (hlate : FiniteMixedEvenResidualBound) :
    ∀ m, 7 ≤ m → m < 331 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  apply cumulative_before_331_of_early_comparisons_and_count_bounds _ hternary hodd hmid hU hlate
  intro m hm hm'
  by_cases h9 : m ≤ 9
  · exact hearly m hm h9
  obtain rfl : m = 10 := by omega
  exact cumulative_ten_of_next_upper_subtotal (hmid.hornUpperSubtotal.trans (by decide))

end Erdos1160

/-- info: 'Erdos1160.cumulative_ten_of_next_upper_subtotal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_ten_of_next_upper_subtotal

/-- info: 'Erdos1160.cumulative_before_331_of_first_three_and_count_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_before_331_of_first_three_and_count_bounds

/-- info: 'Erdos1160.cumulative_eleven_of_loose_count_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eleven_of_loose_count_bounds
