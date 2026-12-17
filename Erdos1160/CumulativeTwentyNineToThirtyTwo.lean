module

public import Erdos1160.CumulativePredecessor
public import Erdos1160.CumulativeUpperHalfCarry
public import Erdos1160.HigmanMiddleComparator
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Carrying the cumulative subtotal through exponents 29 to 32

When expanding to the next dyadic interval, restore the older power of two
and add the new upper half. The triple of that older power pays for the
restored order. The disjoint Higman family then pays for the resulting
subtotal without the preceding power of two.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

open Higman

/-- The new upper-half orders other than the triple of the older dyadic order. -/
noncomputable def upperHalfWithoutTriplePower (m : ℕ) : ℕ :=
  ∑ n ∈ Ico (2 ^ (m - 1) + 1) (2 ^ m) with oddPart n ≠ 3, g n

private theorem cumulativeWithoutPredecessor_carry {m : ℕ} (hm : 2 ≤ m) :
    2 * cumulativeWithoutPredecessor (m + 1) ≤ 2 * cumulativeWithoutPredecessor m +
      3 * g (3 * 2 ^ (m + 1 - 2)) + 2 * upperHalfWithoutTriplePower (m + 1) := by
  have h := two_mul_cumulative_without_largest_succ_le hm
  have hnormal : gWith (HasNormalPrime 3) (3 * 2 ^ (m - 1)) ≤ g (3 * 2 ^ (m - 1)) :=
    Set.ncard_le_ncard (Set.image_mono fun _ hx => hx.1) (classes_finite _)
  unfold cumulativeWithoutPredecessor upperHalfWithoutTriplePower
  simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega]
  omega

private theorem cumulative_29_to_32_of_rational_bounds (H : ℕ → ℚ)
    (hbase : 64 * (cumulativeWithoutPredecessor 28 : ℚ) ≤ 15 * H 28)
    (hthree : ∀ m, 29 ≤ m → m ≤ 32 → 32 * (g (3 * 2 ^ (m - 2)) : ℚ) ≤ H m)
    (hother : ∀ m, 29 ≤ m → m ≤ 32 → 16 * (upperHalfWithoutTriplePower m : ℚ) ≤ H m)
    (hratio : ∀ m, 29 ≤ m → m ≤ 32 → 2 * H (m - 1) ≤ H m)
    (hpos : ∀ m, 28 ≤ m → m ≤ 32 → 0 < H m)
    (hgap : ∀ m, 29 ≤ m → m ≤ 32 →
      255 * H m ≤ 256 * ((g (2 ^ m) - g (2 ^ (m - 1)) : ℕ) : ℚ)) :
    ∀ m, 29 ≤ m → m ≤ 32 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hsub (m : ℕ) (hm : 28 ≤ m) : m ≤ 32 →
      64 * (cumulativeWithoutPredecessor m : ℚ) ≤ 15 * H m := by
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => hbase
    | succ m hm ih =>
      intro hm32
      have h29 : 29 ≤ m + 1 := by omega
      have hprior := ih (by omega)
      have hhalf := hratio (m + 1) h29 hm32
      rw [Nat.add_sub_cancel] at hhalf
      have htotal : 2 * (cumulativeWithoutPredecessor (m + 1) : ℚ) ≤
          2 * (cumulativeWithoutPredecessor m : ℚ) +
            3 * (g (3 * 2 ^ (m + 1 - 2)) : ℚ) + 2 * upperHalfWithoutTriplePower (m + 1) := by
        exact_mod_cast cumulativeWithoutPredecessor_carry (m := m) (by omega)
      linarith only [htotal, hprior, hhalf, hthree (m + 1) h29 hm32, hother (m + 1) h29 hm32]
  intro m hm hm32
  apply cumulative_lt_of_without_predecessor_lt (by omega)
  have hsub' := hsub m (by omega) hm32
  have hp := hpos m (by omega) hm32
  have hg := hgap m hm hm32
  have hlt : (cumulativeWithoutPredecessor m : ℚ) <
      ((g (2 ^ m) - g (2 ^ (m - 1)) : ℕ) : ℚ) := by
    linarith only [hsub', hp, hg]
  exact_mod_cast hlt

private def middleHigmanRational (m : ℕ) : ℚ :=
  (middleHigmanNumerator m : ℚ) / middleHigmanDenominator m

private theorem middle_higman_ratio_check : ∀ m < 33, 29 ≤ m →
    2 * (middleHigmanNumerator (m - 1) * middleHigmanDenominator m) ≤
      middleHigmanNumerator m * middleHigmanDenominator (m - 1) := by
  decide +kernel

private theorem middle_higman_ratio {m : ℕ} (hm : 29 ≤ m) (hm' : m ≤ 32) :
    2 * middleHigmanRational (m - 1) ≤ middleHigmanRational m := by
  have hden (n : ℕ) : (0 : ℚ) < middleHigmanDenominator n := by
    exact_mod_cast middleHigmanDenominator_pos n
  unfold middleHigmanRational
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (hden (m - 1)) (hden m)).mpr
  have h : (2 : ℚ) * ((middleHigmanNumerator (m - 1) : ℚ) * middleHigmanDenominator m) ≤
      (middleHigmanNumerator m : ℚ) * middleHigmanDenominator (m - 1) := by
    exact_mod_cast middle_higman_ratio_check m (by omega) hm
  simpa only [mul_assoc] using h

private theorem le_middle_higman_of_cross {m c a : ℕ}
    (h : c * (middleHigmanDenominator m * a) ≤ middleHigmanNumerator m) :
    (c : ℚ) * a ≤ middleHigmanRational m := by
  have hden : (0 : ℚ) < middleHigmanDenominator m := by
    exact_mod_cast middleHigmanDenominator_pos m
  have h' : (c : ℚ) * ((middleHigmanDenominator m : ℚ) * a) ≤ middleHigmanNumerator m := by
    exact_mod_cast h
  apply (le_div_iff₀ hden).mpr
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h'

/-- The exponent-28 subtotal and the two new-interval budgets suffice for
the cumulative comparison through exponent 32. -/
theorem cumulative_29_to_32_of_bounds
    (hbase : 64 * (middleHigmanDenominator 28 * cumulativeWithoutPredecessor 28) ≤
      15 * middleHigmanNumerator 28)
    (hthree : ∀ m, 29 ≤ m → m ≤ 32 →
      32 * (middleHigmanDenominator m * g (3 * 2 ^ (m - 2))) ≤ middleHigmanNumerator m)
    (hother : ∀ m, 29 ≤ m → m ≤ 32 →
      16 * (middleHigmanDenominator m * upperHalfWithoutTriplePower m) ≤ middleHigmanNumerator m) :
    ∀ m, 29 ≤ m → m ≤ 32 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hden (n : ℕ) : (0 : ℚ) < middleHigmanDenominator n := by
    exact_mod_cast middleHigmanDenominator_pos n
  refine cumulative_29_to_32_of_rational_bounds middleHigmanRational ?_ ?_ ?_
    (fun _ hm hm' => middle_higman_ratio hm hm') ?_ ?_
  · unfold middleHigmanRational
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (hden 28)).mpr
    have h : (64 : ℚ) * ((middleHigmanDenominator 28 : ℚ) * cumulativeWithoutPredecessor 28) ≤
        15 * (middleHigmanNumerator 28 : ℚ) := by exact_mod_cast hbase
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  · intro m hm hm'
    exact_mod_cast le_middle_higman_of_cross (hthree m hm hm')
  · intro m hm hm'
    exact_mod_cast le_middle_higman_of_cross (hother m hm hm')
  · intro m hm hm'
    unfold middleHigmanRational
    exact div_pos (by exact_mod_cast middleHigmanNumerator_pos hm (by omega)) (hden m)
  · intro m hm hm'
    unfold middleHigmanRational
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (hden m)).mpr
    have h : (255 : ℚ) * (middleHigmanNumerator m : ℚ) ≤
        256 * ((middleHigmanDenominator m : ℚ) *
          ((g (2 ^ m) - g (2 ^ (m - 1)) : ℕ) : ℚ)) := by
      exact_mod_cast middle_higman_gap_bound (by omega : 28 ≤ m) (by omega : m ≤ 48)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h

private theorem upperHalfWithoutTriplePower_le_parts (m : ℕ) :
    upperHalfWithoutTriplePower m ≤
      (∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n) +
      (∑ n ∈ Ico 1 (2 ^ m), gWith (fun G => ¬ Group.IsSolvable G) n) +
      ∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1 ∧ oddPart n ≠ 3,
        gWith (fun G => Group.IsSolvable G) n := by
  classical
  let s := {n ∈ Ico (2 ^ (m - 1) + 1) (2 ^ m) | oddPart n ≠ 3}
  let P (n : ℕ) := Even n ∧ oddPart n ≠ 1 ∧ oddPart n ≠ 3
  have hs : s ⊆ Ico 1 (2 ^ m) := by
    intro n hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_filter.mp hn).1
    exact mem_Ico.mpr ⟨(Nat.succ_le_succ (Nat.zero_le _)).trans hl, hu⟩
  calc
    _ ≤ ∑ n ∈ s, ((if Odd n then g n else 0) + gWith (fun G => ¬ Group.IsSolvable G) n +
        if P n then gWith (fun G => Group.IsSolvable G) n else 0) := by
      refine sum_le_sum fun n hn => ?_
      by_cases ho : Odd n
      · have hP : ¬ P n := fun h => (Nat.not_odd_iff_even.mpr h.1) ho
        simp [ho, hP]
      · have he := Nat.not_odd_iff_even.mp ho
        obtain ⟨hmem, hthree⟩ := mem_filter.mp hn
        obtain ⟨hl, hu⟩ := mem_Ico.mp hmem
        have hone : oddPart n ≠ 1 := by
          intro h
          rw [eq_two_pow_of_oddPart_eq_one h] at hl hu
          have hlow := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.succ_le_iff.mp hl)
          have hhigh := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hu
          omega
        have hP : P n := ⟨he, hone, hthree⟩
        rw [ite_eq_right ho, ite_eq_left hP, zero_add, g_eq_solvable_add_nonsolvable, add_comm]
    _ = (∑ n ∈ s with Odd n, g n) + (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) +
        ∑ n ∈ s with P n, gWith (fun G => Group.IsSolvable G) n := by
      simp only [sum_add_distrib, sum_filter]
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add
          (sum_le_sum_of_subset (filter_subset_filter _ hs)) (sum_le_sum_of_subset hs))
        (sum_le_sum_of_subset (filter_subset_filter _ hs))

/-- The budgets for odd orders, nonsolvable classes, and other solvable mixed
even orders give the remaining upper-half budget. -/
theorem upperHalfWithoutTriplePower_budget (m : ℕ)
    (hodd : 64 * (middleHigmanDenominator m * (∑ n ∈ Ico 1 (2 ^ m) with Odd n, g n)) ≤
      middleHigmanNumerator m)
    (hnon : 32 * (middleHigmanDenominator m *
      (∑ n ∈ Ico 1 (2 ^ m), gWith (fun G => ¬ Group.IsSolvable G) n)) ≤ middleHigmanNumerator m)
    (hsolv : 128 * (middleHigmanDenominator m *
      (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1 ∧ oddPart n ≠ 3,
        gWith (fun G => Group.IsSolvable G) n)) ≤ middleHigmanNumerator m) :
    16 * (middleHigmanDenominator m * upperHalfWithoutTriplePower m) ≤ middleHigmanNumerator m := by
  have h := Nat.mul_le_mul_left (middleHigmanDenominator m) (upperHalfWithoutTriplePower_le_parts m)
  rw [Nat.mul_add, Nat.mul_add] at h
  omega

end Erdos1160

/-- info: 'Erdos1160.cumulative_29_to_32_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_29_to_32_of_bounds

/-- info: 'Erdos1160.upperHalfWithoutTriplePower_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.upperHalfWithoutTriplePower_budget
