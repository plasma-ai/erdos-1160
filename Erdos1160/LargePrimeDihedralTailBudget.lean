module

public import Erdos1160.Reduction

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large prime odd-part counts with a normal subgroup of index twice the prime
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem higmanExponent_prime_dihedral_gap {r : ℕ} (hr : 30 ≤ r) :
    higmanExponent (r + 1) + ((r : ℝ) ^ 2 + 4 * r + 2) + 2 * (r + 6 : ℕ) ≤
      higmanExponent (r + 6) := by
  have hshift : 0 ≤ (r : ℝ) - 30 := sub_nonneg.mpr (by exact_mod_cast hr)
  unfold higmanExponent
  push_cast
  nlinarith only [sq_nonneg ((r : ℝ) - 30), hshift]

private theorem mul_prime_dihedral_order_count_le {M C m L k p : ℕ} {f : ℕ → ℕ}
    (hpower : PowerUpperBound M C)
    (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m) (hbudget : L * C ≤ 2 ^ m)
    (hp : 17 ≤ p) (hn : 2 ^ (k + 1) * p < 2 ^ m)
    (hcount : f (2 ^ (k + 1) * p) ≤ 2 ^ (k ^ 2 + 4 * k + 2) * g (2 ^ k)) :
    L * 2 ^ m * f (2 ^ (k + 1) * p) ≤ g (2 ^ m) := by
  have hkm : k + 6 ≤ m := by
    have h : 2 ^ (k + 1 + 4) < 2 ^ m := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left _ (by omega : (2 : ℕ) ^ 4 ≤ p)).trans_lt hn
    have hd := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
    omega
  let r := m - 6
  let w : ℝ := (r : ℝ) ^ 2 + 4 * r + 2
  have hkr : k ≤ r := by dsimp [r]; omega
  have hr : r + 6 = m := by dsimp [r]; omega
  have hcut : M ≤ r + 1 := by dsimp [r]; omega
  have hgap : higmanExponent (r + 1) + w + 2 * (m : ℝ) ≤ higmanExponent m := by
    simpa only [w, hr] using higmanExponent_prime_dihedral_gap (r := r) (by omega)
  have hweight : k ^ 2 + 4 * k + 2 ≤ r ^ 2 + 4 * r + 2 := by gcongr
  have hf : (f (2 ^ (k + 1) * p) : ℝ) ≤ (2 : ℝ) ^ w * g (2 ^ r) := by
    rw [show w = ((r ^ 2 + 4 * r + 2 : ℕ) : ℝ) by dsimp only [w]; push_cast; rfl,
      Real.rpow_natCast]
    exact_mod_cast hcount.trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) hweight) (g_pow_mono hkr))
  have hupper : (g (2 ^ r) : ℝ) ≤ C * (2 : ℝ) ^ higmanExponent (r + 1) :=
    (hpower r hcut).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (sub_le_self _ (Nat.cast_nonneg r))) (Nat.cast_nonneg C))
  have hweighted : (f (2 ^ (k + 1) * p) : ℝ) ≤
      C * (2 : ℝ) ^ (higmanExponent (r + 1) + w) := by
    calc
      _ ≤ (2 : ℝ) ^ w * g (2 ^ r) := hf
      _ ≤ (2 : ℝ) ^ w * (C * (2 : ℝ) ^ higmanExponent (r + 1)) := by gcongr
      _ = _ := by rw [Real.rpow_add two_pos (higmanExponent (r + 1)) w]; ring
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hre : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * f (2 ^ (k + 1) * p) ≤ g (2 ^ m) := by
    calc
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * (C * (2 : ℝ) ^ (higmanExponent (r + 1) + w)) := by gcongr
      _ = (L * C : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (higmanExponent (r + 1) + w) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (higmanExponent (r + 1) + w) := by gcongr
      _ = (2 : ℝ) ^ (higmanExponent (r + 1) + w + 2 * (m : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ higmanExponent m := Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap
      _ ≤ _ := higman_lower_bound (by omega)
  rw [Real.rpow_natCast] at hre
  exact_mod_cast hre

/-- The quadratic weight for the prime dihedral quotient fits any fixed
share of the large odd-part count. -/
theorem mul_sum_large_prime_dihedral_classes_le {M C m L : ℕ} {f : ℕ → ℕ}
    (hpower : PowerUpperBound M C)
    (hclasses : ∀ k p : ℕ, 17 ≤ p → p.Prime →
      f (2 ^ (k + 1) * p) ≤ 2 ^ (k ^ 2 + 4 * k + 2) * g (2 ^ k))
    (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ (oddPart n).Prime ∧ 2 ∣ n, f n) ≤
      g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ (oddPart n).Prime ∧ 2 ∣ n
  have hcard : S.card ≤ 2 ^ m :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, L * 2 ^ m * f n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hi, hlarge, hp, htwo⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnm⟩ := mem_Ico.mp hi
      have ha : 0 < n.factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega) htwo
      let k := n.factorization 2 - 1
      have horder : 2 ^ (k + 1) * oddPart n = n := by
        rw [show k + 1 = n.factorization 2 by dsimp [k]; omega, two_pow_mul_oddPart]
      exact horder ▸ mul_prime_dihedral_order_count_le hpower hm hM hbudget hlarge
        (horder.symm ▸ hnm) (hclasses k (oddPart n) hlarge hp)
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_prime_dihedral_classes_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_prime_dihedral_classes_le
