module

public import Erdos1160.OddParts
public import Erdos1160.PowerMonotone

/-!
# Cumulative sums after omitting the preceding dyadic order

The direct-product injection reserves the preceding dyadic count.
These identities describe the remaining orders and how their sum changes
when the exponent grows.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The cumulative sum with the immediately preceding power of two omitted. -/
noncomputable def cumulativeWithoutPredecessor (m : ℕ) : ℕ :=
  ∑ n ∈ (Ico 1 (2 ^ m)).erase (2 ^ (m - 1)), g n

/-- The omitted order and the remaining subtotal form the cumulative sum. -/
theorem cumulative_eq_without_predecessor_add {m : ℕ} (hm : 1 ≤ m) :
    (∑ n ∈ Ico 1 (2 ^ m), g n) = cumulativeWithoutPredecessor m + g (2 ^ (m - 1)) := by
  symm
  exact sum_erase_add _ _ (mem_Ico.mpr ⟨Nat.one_le_two_pow,
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)⟩)

/-- Adding a dyadic interval restores the previously omitted power and
excludes its upper endpoint from the new subtotal. -/
theorem cumulativeWithoutPredecessor_succ {m : ℕ} (hm : 1 ≤ m) :
    cumulativeWithoutPredecessor (m + 1) = cumulativeWithoutPredecessor m + g (2 ^ (m - 1)) +
      ∑ n ∈ Ico (2 ^ m + 1) (2 ^ (m + 1)), g n := by
  have hpow : 2 ^ m < 2 ^ (m + 1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsplit : (Ico 1 (2 ^ (m + 1))).erase (2 ^ m) =
      Ico 1 (2 ^ m) ∪ Ico (2 ^ m + 1) (2 ^ (m + 1)) := by
    ext n
    simp only [mem_erase, mem_Ico, mem_union]
    omega
  have hdisj : Disjoint (Ico 1 (2 ^ m)) (Ico (2 ^ m + 1) (2 ^ (m + 1))) := by
    refine disjoint_left.mpr fun n h₁ h₂ => ?_
    have := (mem_Ico.mp h₁).2
    have := (mem_Ico.mp h₂).1
    omega
  unfold cumulativeWithoutPredecessor
  rw [Nat.add_sub_cancel, hsplit, sum_union hdisj]
  exact congrArg (· + ∑ n ∈ Ico (2 ^ m + 1) (2 ^ (m + 1)), g n)
    (cumulative_eq_without_predecessor_add hm)

/-- The pure-power terms older than the omitted order can be bounded by
the largest of them, leaving a separate nonpower contribution. -/
theorem cumulativeWithoutPredecessor_le_nonpower_add {m : ℕ} (hm : 2 ≤ m) :
    cumulativeWithoutPredecessor m ≤
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n) + (m - 1) * g (2 ^ (m - 2)) := by
  let s := (Ico 1 (2 ^ m)).erase (2 ^ (m - 1))
  have hsub : {n ∈ s | oddPart n = 1} ⊆ (range (m - 1)).image (2 ^ ·) := by
    intro n hn
    obtain ⟨hne, hnrange⟩ := mem_erase.mp (mem_filter.mp hn).1
    have he := eq_two_pow_of_oddPart_eq_one (mem_filter.mp hn).2
    have hlt := (mem_Ico.mp hnrange).2
    have hrlt : n.factorization 2 < m :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (he ▸ hlt)
    have hrne : n.factorization 2 ≠ m - 1 := by
      intro hr
      exact hne (he.trans (congrArg (2 ^ ·) hr))
    exact mem_image.mpr ⟨_, mem_range.mpr (by omega), he.symm⟩
  have hpower :
      (∑ n ∈ s with oddPart n = 1, g n) ≤ (m - 1) * g (2 ^ (m - 2)) := by
    calc
      _ ≤ ∑ n ∈ (range (m - 1)).image (2 ^ ·), g n := sum_le_sum_of_subset hsub
      _ = ∑ a ∈ range (m - 1), g (2 ^ a) :=
        sum_image fun _ _ _ _ h => Nat.pow_right_injective (by decide : 1 < 2) h
      _ ≤ ∑ _a ∈ range (m - 1), g (2 ^ (m - 2)) :=
        sum_le_sum fun a ha => g_pow_mono (by have := mem_range.mp ha; omega)
      _ = _ := by simp
  have hnon :
      (∑ n ∈ s with oddPart n ≠ 1, g n) ≤ ∑ n ∈ Ico 1 (2 ^ m) with oddPart n ≠ 1, g n :=
    sum_le_sum_of_subset (filter_subset_filter _ (erase_subset _ _))
  have hsplit :
      cumulativeWithoutPredecessor m =
        (∑ n ∈ s with oddPart n = 1, g n) + ∑ n ∈ s with oddPart n ≠ 1, g n :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit, add_comm]
  exact Nat.add_le_add hnon hpower

/-- An upper bound on the subtotal below the disjoint count gives the
strict cumulative comparison. -/
theorem cumulative_lt_of_without_predecessor_lt {m : ℕ} (hm : 1 ≤ m)
    (h : cumulativeWithoutPredecessor m < g (2 ^ m) - g (2 ^ (m - 1))) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  rw [cumulative_eq_without_predecessor_add hm]
  omega

end Erdos1160

/-- info: 'Erdos1160.cumulativeWithoutPredecessor_le_nonpower_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulativeWithoutPredecessor_le_nonpower_add
