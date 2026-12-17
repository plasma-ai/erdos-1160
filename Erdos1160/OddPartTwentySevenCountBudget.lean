module

public import Erdos1160.OddParts
public import Erdos1160.OddPartTwentySevenHigmanBudgetFrom256
public import Erdos1160.OddPartTwentySevenNonnormalHigmanBudgetFrom256

import all Erdos1160.PrimeSquareCountBudget
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The order counts at odd part twenty-seven

The normal odd Sylow family uses half of the allowance. Each of the two
nonnormal quotient sizes uses one quarter. The unused binary digits in
the respective exponent estimates account for these shares.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The count at one binary core and one complement exponent for the
normal odd Sylow family. -/
noncomputable def oddPartTwentySevenNormalTerm (r u : ℕ) : ℕ :=
  2 ^ (min 3 u * r.choose 2 + r * (u + 1).choose 2 + 6 * r + 23) * g (2 ^ r)

/-- The count for a fixed nonnormal quotient size, when that quotient
can occur at the specified order. -/
noncomputable def oddPartTwentySevenNonnormalTerm (a u d c b : ℕ) : ℕ :=
  if u ≤ a then 2 ^ (d * (a - u).choose 2 + c * (a - u) + b) * g (2 ^ (a - u)) else 0

/-- The sum of the normal and the two nonnormal bounds at binary exponent
`a` and odd part twenty-seven. -/
noncomputable def oddPartTwentySevenOrderUpperBound (a : ℕ) : ℕ :=
  (∑ u ∈ Icc 1 (min a 5), oddPartTwentySevenNormalTerm (a - u) u) +
    oddPartTwentySevenNonnormalTerm a 3 2 12 513 +
    oddPartTwentySevenNonnormalTerm a 4 3 21 2249

private theorem oddPartTwentySeven_cutoff {a m : ℕ} (hn : 2 ^ a * 27 < 2 ^ m) :
    a + 5 ≤ m := by
  have h : (2 : ℕ) ^ (a + 4) < 2 ^ m := calc
    _ = 2 ^ a * 16 := by norm_num [pow_add]
    _ ≤ 2 ^ a * 27 := Nat.mul_le_mul_left _ (by decide)
    _ < _ := hn
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h

private theorem mul_oddPartTwentySeven_weight_le {C L m r w : ℕ} {e : ℝ} (hm : 256 ≤ m)
    (hbudget : L * C ≤ 2 ^ m) (hcore : (g (2 ^ r) : ℝ) ≤ C * (2 : ℝ) ^ e)
    (hgap : e + (w : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m) :
    L * 2 ^ m * 2 ^ m * (2 ^ w * g (2 ^ r)) ≤ g (2 ^ m) := by
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hre : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) *
      ((2 : ℝ) ^ (w : ℝ) * g (2 ^ r)) ≤ g (2 ^ m) := by
    calc
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) *
          ((2 : ℝ) ^ (w : ℝ) * ((C : ℝ) * (2 : ℝ) ^ e)) := by gcongr
      _ = (L * C : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) *
          ((2 : ℝ) ^ (w : ℝ) * (2 : ℝ) ^ e) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) *
          ((2 : ℝ) ^ (w : ℝ) * (2 : ℝ) ^ e) := by gcongr
      _ = (2 : ℝ) ^ (e + w + 3 * (m : ℝ)) := by
        repeat rw [← Real.rpow_add two_pos]
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ higmanExponent m := Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap
      _ ≤ _ := higman_lower_bound (by omega)
  simp only [Real.rpow_natCast] at hre
  exact_mod_cast hre

private theorem twice_mul_oddPartTwentySeven_normal_term_le {M C L m a u : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ a * 27 < 2 ^ m)
    (hu : u ∈ Icc 1 (min a 5)) :
    2 * (L * 2 ^ m * 2 ^ m * oddPartTwentySevenNormalTerm (a - u) u) ≤ g (2 ^ m) := by
  obtain ⟨hu1, hu⟩ := mem_Icc.mp hu
  have hua : u ≤ a := hu.trans (min_le_left _ _)
  have hu5 : u ≤ 5 := hu.trans (min_le_right _ _)
  let r := a - u
  let s := m - r
  let w := min 3 u * r.choose 2 + r * (u + 1).choose 2 + 6 * r + 24
  have ham := oddPartTwentySeven_cutoff hn
  have hra : r + u = a := Nat.sub_add_cancel hua
  have hrm : r ≤ m := (Nat.sub_le _ _).trans (by omega)
  have hsum : m = r + s := (Nat.add_sub_of_le hrm).symm
  have hus : u + 5 ≤ s := by omega
  have hcore : ∃ e : ℝ, (g (2 ^ r) : ℝ) ≤ C * (2 : ℝ) ^ e ∧
      e + (w : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m := by
    by_cases hr : 10 * r ≤ 7 * m
    · exact ⟨(r + 1).choose 3, prime_square_core_presentation_bound hpower r,
        higmanExponent_odd_part_twenty_seven_low_from_256 hm hr hu5⟩
    · exact ⟨higmanExponent (r + 1) - r, hpower r (by omega),
        higmanExponent_odd_part_twenty_seven_high_from_256 hsum hm (by omega) (by omega) hu5 hus⟩
  obtain ⟨e, he, hgap⟩ := hcore
  have hterm : 2 * oddPartTwentySevenNormalTerm r u = 2 ^ w * g (2 ^ r) := by
    rw [oddPartTwentySevenNormalTerm, ← mul_assoc, ← pow_succ']
  calc
    _ = L * 2 ^ m * 2 ^ m * (2 * oddPartTwentySevenNormalTerm r u) := by ring
    _ ≤ _ := by
      rw [hterm]
      exact mul_oddPartTwentySeven_weight_le hm hbudget he hgap

private theorem twice_mul_oddPartTwentySeven_normal_sum_le {M C L m a : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ a * 27 < 2 ^ m) :
    2 * (L * 2 ^ m * (∑ u ∈ Icc 1 (min a 5), oddPartTwentySevenNormalTerm (a - u) u)) ≤
      g (2 ^ m) := by
  let U := Icc 1 (min a 5)
  have hU : U.card ≤ 5 := by
    dsimp [U]
    rw [Nat.card_Icc]
    exact (by omega : min a 5 + 1 - 1 ≤ 5)
  have hUm : U.card ≤ 2 ^ m :=
    hU.trans ((by decide : 5 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ u ∈ U, 2 * (L * 2 ^ m * 2 ^ m * oddPartTwentySevenNormalTerm (a - u) u) := by
      simp only [U, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ _u ∈ U, g (2 ^ m) := sum_le_sum fun _ hu =>
      twice_mul_oddPartTwentySeven_normal_term_le hpower hm hM hbudget hn hu
    _ = U.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hUm

private theorem four_mul_oddPartTwentySeven_nonnormal_term_le {M C L m a u d c b : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ a * 27 < 2 ^ m)
    (hu : 3 ≤ u) (hd : d ≤ 3) (hdu : d + 1 ≤ u) (hc : c ≤ 21) (hb : b + 2 ≤ 2252) :
    4 * (L * 2 ^ m * oddPartTwentySevenNonnormalTerm a u d c b) ≤ g (2 ^ m) := by
  by_cases hua : u ≤ a
  · let r := a - u
    let s := m - r
    let w := d * r.choose 2 + c * r + b + 2
    have ham := oddPartTwentySeven_cutoff hn
    have hra : r + u = a := Nat.sub_add_cancel hua
    have hrm : r ≤ m := (Nat.sub_le _ _).trans (by omega)
    have hsum : m = r + s := (Nat.add_sub_of_le hrm).symm
    have hus : u + 5 ≤ s := by omega
    have hs : 8 ≤ s := by omega
    have hds : d + 6 ≤ s := by omega
    have hcore : ∃ e : ℝ, (g (2 ^ r) : ℝ) ≤ C * (2 : ℝ) ^ e ∧
        e + (w : ℝ) + 3 * (m : ℝ) ≤ higmanExponent m := by
      have hw : d * r.choose 2 + c * r + (b + 2) = w := by dsimp only [w]; omega
      by_cases hr : 10 * r ≤ 7 * m
      · refine ⟨(r + 1).choose 3, prime_square_core_presentation_bound hpower r, ?_⟩
        exact hw ▸ higmanExponent_odd_part_twenty_seven_nonnormal_low_from_256 hm hr hd hc hb
      · refine ⟨higmanExponent (r + 1) - r, hpower r (by omega), ?_⟩
        exact hw ▸ higmanExponent_odd_part_twenty_seven_nonnormal_high_from_256
          hsum hm (by omega) hs hd hds hc hb
    obtain ⟨e, he, hgap⟩ := hcore
    have hterm : 4 * oddPartTwentySevenNonnormalTerm a u d c b = 2 ^ w * g (2 ^ r) := by
      rw [oddPartTwentySevenNonnormalTerm, ite_eq_left hua, show (4 : ℕ) = 2 ^ 2 by decide,
        ← mul_assoc, ← pow_add, Nat.add_comm 2]
    calc
      _ = L * 2 ^ m * (4 * oddPartTwentySevenNonnormalTerm a u d c b) := by ring
      _ = L * 2 ^ m * (2 ^ w * g (2 ^ r)) := by rw [hterm]
      _ ≤ L * 2 ^ m * 2 ^ m * (2 ^ w * g (2 ^ r)) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos m))
      _ ≤ _ := mul_oddPartTwentySeven_weight_le hm hbudget he hgap
  · simp [oddPartTwentySevenNonnormalTerm, hua]

/-- The three counts for one order fit the dyadic allowance with one
factor of `2^m` reserved for summation over orders. -/
theorem mul_odd_part_twenty_seven_order_le {M C L m a q : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ a * 27 < 2 ^ m)
    (hcount : q ≤ oddPartTwentySevenOrderUpperBound a) :
    L * 2 ^ m * q ≤ g (2 ^ m) := by
  have hnormal := twice_mul_oddPartTwentySeven_normal_sum_le hpower hm hM hbudget hn
  have hn3 := four_mul_oddPartTwentySeven_nonnormal_term_le (u := 3) (d := 2) (c := 12) (b := 513)
    hpower hm hM hbudget hn (by decide) (by decide) (by decide) (by decide) (by decide)
  have hn4 := four_mul_oddPartTwentySeven_nonnormal_term_le (u := 4) (d := 3) (c := 21) (b := 2249)
    hpower hm hM hbudget hn (by decide) (by decide) (by decide) (by decide) (by decide)
  apply (Nat.mul_le_mul_left _ hcount).trans
  simp only [oddPartTwentySevenOrderUpperBound, Nat.mul_add]
  omega

open Classical in
/-- The counts at odd part twenty-seven fit one share of the dyadic
count at every exponent from 256. -/
theorem mul_sum_odd_part_twenty_seven_le {M C L m : ℕ} {f : ℕ → ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m)
    (hcount : ∀ a, 2 ^ a * 27 < 2 ^ m → f (2 ^ a * 27) ≤ oddPartTwentySevenOrderUpperBound a) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 27, f n) ≤ g (2 ^ m) := by
  let orders := (Ico 1 (2 ^ m)).filter fun n => oddPart n = 27
  have hcard : orders.card ≤ 2 ^ m :=
    (card_filter_le (Ico 1 (2 ^ m)) _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ orders, L * 2 ^ m * f n := by rw [← mul_sum]; ring
    _ ≤ ∑ _n ∈ orders, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hnI, hn27⟩ := mem_filter.mp hn
      have he : 2 ^ n.factorization 2 * 27 = n := hn27 ▸ two_pow_mul_oddPart n
      have hnm : 2 ^ n.factorization 2 * 27 < 2 ^ m := he.symm ▸ (mem_Ico.mp hnI).2
      rw [← he]
      exact mul_odd_part_twenty_seven_order_le hpower hm hM hbudget hnm (hcount _ hnm)
    _ = orders.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

end Erdos1160

/-- info: 'Erdos1160.mul_odd_part_twenty_seven_order_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_part_twenty_seven_order_le

/-- info: 'Erdos1160.mul_sum_odd_part_twenty_seven_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_odd_part_twenty_seven_le
