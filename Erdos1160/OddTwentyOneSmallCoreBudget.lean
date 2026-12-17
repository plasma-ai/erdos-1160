module

public import Erdos1160.OddTwentyOneSmallCoreCount
public import Erdos1160.OddPartTwentySevenCountBudget

import all Erdos1160.OddPartTwentySevenCountBudget
import all Erdos1160.PrimeSquareCountBudget

/-!
# The effective allowance for the order-168 quotient family
-/

@[expose] public section

namespace Erdos1160

/-- The order-168 quotient family at odd part twenty-one fits the
per-order allowance from exponent 256. -/
theorem mul_odd_twenty_one_small_core_quotient_le {M C r m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ r * 168 < 2 ^ m) :
    L * 2 ^ m * gWith (OddTwentyOneSmallCoreQuotientFamily r) (2 ^ r * 168) ≤ g (2 ^ m) := by
  let s := m - r
  let w := r * r + 28 * r + 16
  have hrs : r + 8 ≤ m := by
    have h := (Nat.mul_le_mul_left (2 ^ r) (by decide : (2 : ℕ) ^ 7 ≤ 168)).trans_lt hn
    rw [← pow_add] at h
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  have hsum : m = r + s := (Nat.add_sub_of_le (by omega : r ≤ m)).symm
  have hs : 8 ≤ s := by omega
  have hR0 : 0 ≤ (r : ℝ) := by positivity
  have hcore : ∃ e : ℝ, (g (2 ^ r) : ℝ) ≤ C * (2 : ℝ) ^ e ∧
      e + (w : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m := by
    by_cases hr : 10 * r ≤ 7 * m
    · have hle : (w : ℝ) ≤ ((3 * r.choose 2 + 21 * r + 2252 : ℕ) : ℝ) := by
        simp only [w, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_choose_two]
        nlinarith only [sq_nonneg ((r : ℝ) - 9), hR0]
      refine ⟨(r + 1).choose 3, prime_square_core_presentation_bound hpower r, ?_⟩
      calc
        _ ≤ ((r + 1).choose 3 : ℝ) + ((3 * r.choose 2 + 21 * r + 2252 : ℕ) : ℝ) + 3 * (m : ℝ) :=
          by linarith only [hle]
        _ ≤ _ := higmanExponent_odd_part_twenty_seven_nonnormal_low_from_256
          (d := 3) (c := 21) (b := 2252) hm hr le_rfl le_rfl le_rfl
    · have hratio : 7 * m ≤ 10 * r := by omega
      have hBase := @higmanExponent_odd_part_twenty_seven_high_from_256
        m r s 3 hsum hm hratio (by decide) (by decide) hs
      have h35 : (35 : ℝ) ≤ r := by exact_mod_cast (show 35 ≤ r by omega)
      have hle : (w : ℝ) ≤ ((min 3 3 * r.choose 2 + r * (3 + 1).choose 2 + 6 * r + 24 : ℕ) : ℝ) := by
        simp only [w, show min 3 3 = 3 by decide, show (3 + 1 : ℕ).choose 2 = 6 by decide,
          Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_choose_two]
        nlinarith only [mul_nonneg hR0 (sub_nonneg.mpr h35)]
      refine ⟨higmanExponent (r + 1) - (r : ℝ), hpower r (by omega), ?_⟩
      apply le_trans ?_ hBase
      linarith only [hle]
  obtain ⟨e, he, hgap⟩ := hcore
  have hb : L * 2 ^ m * 2 ^ m * (2 ^ w * g (2 ^ r)) ≤ g (2 ^ m) :=
    mul_oddPartTwentySeven_weight_le (r := r) (w := w) hm hbudget he hgap
  calc
    _ ≤ L * 2 ^ m * (g (2 ^ r) * 2 ^ w) :=
      Nat.mul_le_mul_left _ (gWith_odd_twenty_one_small_core_quotient_le r)
    _ = L * 2 ^ m * (2 ^ w * g (2 ^ r)) := by rw [Nat.mul_comm (g (2 ^ r))]
    _ ≤ L * 2 ^ m * 2 ^ m * (2 ^ w * g (2 ^ r)) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m))
    _ ≤ _ := hb

end Erdos1160

/-- info: 'Erdos1160.mul_odd_twenty_one_small_core_quotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_twenty_one_small_core_quotient_le
