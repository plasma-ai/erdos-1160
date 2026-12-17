module

public import Erdos1160.BoundedOddPartFiniteSum
public import Erdos1160.OddThirtyThreeRelativeCount

import Erdos1160.CrudePowerBound
import Erdos1160.HigmanBound
import Erdos1160.RelativeSmallOddArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted counts at odd parts thirty-three and thirty-five
-/

@[expose] public section

open Filter Finset

namespace Erdos1160

private theorem fixed_odd_part_exponent_add_five_lt {m a q : ℕ}
    (hq : 32 ≤ q) (hn : 2 ^ a * q < 2 ^ m) : a + 5 < m := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ hq).trans_lt hn

private theorem mul_fixed_odd_part_order_count_le_of_cutoff {M C L m a q K : ℕ}
    (hpower : PowerUpperBound M C) (hcut : M ≤ a + 1)
    (ha : 55 ≤ a) (hm : 256 ≤ m) (hbudget : L * C ≤ 2 ^ m)
    (hq : 32 ≤ q) (hK : K ≤ 4924)
    (hrelative : g (2 ^ a * q) ≤ g (2 ^ a) * 2 ^ (a ^ 2 + 4 * a + K))
    (hn : 2 ^ a * q < 2 ^ m) :
    L * 2 ^ m * g (2 ^ a * q) ≤ g (2 ^ m) := by
  let t := m - (a + 1)
  have hstep := fixed_odd_part_exponent_add_five_lt hq hn
  have ht : 5 ≤ t := by omega
  have hmt : a + 1 + t = m := Nat.add_sub_of_le (by omega)
  have hgap := higmanExponent_add_relative_gap_ge a t ht
  rw [hmt] at hgap
  have hmtR : (a : ℝ) + 1 + t = m := by exact_mod_cast hmt
  have hKR : (K : ℝ) ≤ 4924 := by exact_mod_cast hK
  have hcost : (a : ℝ) ^ 2 + 4 * a + K + 2 * m ≤ 2 / 9 * (a : ℝ) ^ 2 * t := by
    by_cases ha' : 240 ≤ a
    · have haR : (240 : ℝ) ≤ a := by exact_mod_cast ha'
      have htR : (5 : ℝ) ≤ t := by exact_mod_cast ht
      have hsmall : 6 * (a : ℝ) + 4936 ≤ (a : ℝ) ^ 2 / 9 := by
        nlinarith only [haR, sq_nonneg ((a : ℝ) - 240)]
      have hsq : (9 : ℝ) ≤ (a : ℝ) ^ 2 := by
        nlinarith only [haR, sq_nonneg ((a : ℝ) - 240)]
      have hlarge := mul_le_mul_of_nonneg_right hsq (sub_nonneg.mpr htR)
      nlinarith only [hsmall, hlarge, hmtR, hKR]
    · have haR : (55 : ℝ) ≤ a := by exact_mod_cast ha
      have htR : (16 : ℝ) ≤ t := by exact_mod_cast (show 16 ≤ t by omega)
      have hsmall : (a : ℝ) ^ 2 + 6 * a + 4926 ≤ 16 * (2 / 9 * (a : ℝ) ^ 2 - 2) := by
        nlinarith only [haR, sq_nonneg ((a : ℝ) - 55)]
      have hnonneg : 0 ≤ 2 / 9 * (a : ℝ) ^ 2 - 2 := by
        nlinarith only [haR, sq_nonneg ((a : ℝ) - 55)]
      have hlarge := mul_le_mul_of_nonneg_left htR hnonneg
      nlinarith only [hsmall, hlarge, hmtR, hKR]
  have hcoef : (((2 : ℕ) ^ (a ^ 2 + 4 * a + K) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [hcost, hgap]
  have hstruct : (g (2 ^ a * q) : ℝ) ≤
      (g (2 ^ a) : ℝ) * (((2 : ℕ) ^ (a ^ 2 + 4 * a + K) : ℕ) : ℝ) := by
    exact_mod_cast hrelative
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hcount : (g (2 ^ a * q) : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ)) := by
    refine hstruct.trans ?_
    calc
      _ ≤ (C * (2 : ℝ) ^ (higmanExponent (a + 1) - (a : ℝ))) *
          (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) :=
        mul_le_mul (hpower a hcut) hcoef (by positivity) (by positivity)
      _ = C * (2 : ℝ) ^ (higmanExponent m - (a : ℝ) - 2 * m) := by
        rw [mul_assoc, ← Real.rpow_add htwo]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith only [show (0 : ℝ) ≤ a by positivity])) (by positivity)
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hreal : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * g (2 ^ a * q) ≤ g (2 ^ m) := by
    calc
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (m : ℝ) *
          (C * (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) := by gcongr
      _ = ((L : ℝ) * C) * ((2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ (m : ℝ) *
          (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_right hbudgetR (by positivity)
      _ = (2 : ℝ) ^ higmanExponent m := by
        rw [← Real.rpow_add htwo, ← Real.rpow_add htwo]
        congr 1
        ring
      _ ≤ _ := higman_lower_bound (by omega)
  rw [Real.rpow_natCast] at hreal
  exact_mod_cast hreal

/-- The quadratic gain of the odd-part-thirty-three interval pays for one
odd action, the quotient catalogue and the sum over orders. -/
theorem mul_odd_thirty_three_order_count_le {M C L m a : ℕ}
    (hpower : PowerUpperBound M C) (hcut : M ≤ a + 1)
    (ha : 256 ≤ a) (hbudget : L * C ≤ 2 ^ m)
    (hn : 2 ^ a * 33 < 2 ^ m) :
    L * 2 ^ m * g (2 ^ a * 33) ≤ g (2 ^ m) := by
  have hstep := fixed_odd_part_exponent_add_five_lt (by decide) hn
  exact mul_fixed_odd_part_order_count_le_of_cutoff hpower hcut (by omega) (by omega)
    hbudget (by decide) (by decide) (g_two_pow_mul_thirty_three_le a) hn

set_option exponentiation.threshold 166000 in
private theorem mul_fixed_odd_part_small_order_count_le {m a q K : ℕ}
    (hm : 256 ≤ m) (ha : a ≤ 54) (hK : K ≤ 4924)
    (hrelative : g (2 ^ a * q) ≤ g (2 ^ a) * 2 ^ (a ^ 2 + 4 * a + K)) :
    128 * 2 ^ m * g (2 ^ a * q) ≤ g (2 ^ m) := by
  have hcount : g (2 ^ a * q) ≤ 2 ^ 166000 := by
    have hpow := (Nat.le_self_pow (by decide : 3 ≠ 0) (g (2 ^ a))).trans (g_two_pow_cube_le a)
    have hexp : a ^ 3 + (a ^ 2 + 4 * a + K) ≤ 166000 := calc
      _ ≤ 54 ^ 3 + (54 ^ 2 + 4 * 54 + 4924) :=
        Nat.add_le_add (Nat.pow_le_pow_left ha 3)
          (Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left ha 2) (Nat.mul_le_mul_left 4 ha)) hK)
      _ ≤ _ := by decide
    calc
      _ ≤ g (2 ^ a) * 2 ^ (a ^ 2 + 4 * a + K) := hrelative
      _ ≤ 2 ^ (a ^ 3) * 2 ^ (a ^ 2 + 4 * a + K) := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ (a ^ 3 + (a ^ 2 + 4 * a + K)) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hexp
  have hmR : (256 : ℝ) ≤ m := by exact_mod_cast hm
  have hcube : (m : ℝ) ^ 2 * ((m : ℝ) - 60) ≥ 0 :=
    mul_nonneg (sq_nonneg (m : ℝ)) (by linarith only [hmR])
  have hj : (m : ℝ) ^ 3 / 15 ≤ higmanExponent m := by
    unfold higmanExponent
    nlinarith only [hcube, hmR]
  have hsq : (65536 : ℝ) ≤ (m : ℝ) ^ 2 := by
    nlinarith only [hmR, sq_nonneg ((m : ℝ) - 256)]
  have hprod := mul_le_mul_of_nonneg_right hsq (show 0 ≤ (m : ℝ) by positivity)
  have hexp : ((166007 + m : ℕ) : ℝ) ≤ higmanExponent m := by
    push_cast
    nlinarith only [hj, hprod, hmR]
  have hreal := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp).trans
    (higman_lower_bound (by omega : 7 ≤ m))
  rw [Real.rpow_natCast] at hreal
  calc
    _ ≤ 128 * 2 ^ m * 2 ^ 166000 := Nat.mul_le_mul_left _ hcount
    _ = 2 ^ (166007 + m) := by
      rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ _ := by exact_mod_cast hreal

set_option exponentiation.threshold 4924 in
private theorem g_two_pow_mul_thirty_five_le (a : ℕ) :
    g (2 ^ a * 35) ≤ g (2 ^ a) * 2 ^ (a ^ 2 + 4 * a + 4924) := by
  have h := g_two_pow_mul_odd_prime_times_prime_power_le (q := 35) (r := 5) (p := 7) (v := 1) a
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show a ^ 2 + 2 * a * (1 + 1) = a ^ 2 + 4 * a by ring] at h
  have hcatalogue : 36 * (35 : ℕ).factorial ^ 37 ≤ 2 ^ 4924 := by decide +kernel
  calc
    _ ≤ g (2 ^ a) * (36 * (35 : ℕ).factorial ^ 37 * 2 ^ (a ^ 2 + 4 * a)) := h
    _ ≤ g (2 ^ a) * (2 ^ 4924 * 2 ^ (a ^ 2 + 4 * a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcatalogue)
    _ = _ := by rw [← pow_add, Nat.add_comm 4924]

open Classical in
private theorem mul_sum_fixed_odd_parts_le_from_256 {m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hpower : PowerUpperBound 56 16) (hm : 256 ≤ m)
    (hcatalogue : ∀ q, P q → ∃ K, 32 ≤ q ∧ K ≤ 4924 ∧
      ∀ a, g (2 ^ a * q) ≤ g (2 ^ a) * 2 ^ (a ^ 2 + 4 * a + K)) :
    128 * (∑ n ∈ Ico 1 (2 ^ m) with P (oddPart n), g n) ≤ g (2 ^ m) := by
  let O := (Ico 1 (2 ^ m)).filter fun n => P (oddPart n)
  have hcard : O.card ≤ 2 ^ m :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  have hbudget : 128 * 16 ≤ 2 ^ m := calc
    _ = 2 ^ 11 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ O, 128 * 2 ^ m * g n := by rw [← mul_sum]; ring
    _ ≤ ∑ _n ∈ O, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hi, ho⟩ := mem_filter.mp hn
      obtain ⟨K, hq, hK, hrelative⟩ := hcatalogue (oddPart n) ho
      have heq := two_pow_mul_oddPart n
      have hlt : n < 2 ^ m := (mem_Ico.mp hi).2
      rw [← heq] at hlt ⊢
      by_cases ha : 55 ≤ n.factorization 2
      · exact mul_fixed_odd_part_order_count_le_of_cutoff hpower (by omega) ha hm
          hbudget hq hK (hrelative _) hlt
      · exact mul_fixed_odd_part_small_order_count_le hm (by omega) hK (hrelative _)
    _ = O.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

open Classical in
/-- Odd part thirty-three uses at most one sixty-fourth of the dyadic count
from the strict cutoff. -/
theorem mul_sum_odd_thirty_three_le_from_256 {m : ℕ}
    (hpower : PowerUpperBound 56 16) (hm : 256 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 33, g n) ≤ g (2 ^ m) := by
  have h := @mul_sum_fixed_odd_parts_le_from_256 m (· = 33) (fun _ => inferInstance) hpower hm (by
    intro q hq
    subst q
    exact ⟨4311, by decide, by decide, g_two_pow_mul_thirty_three_le⟩)
  exact (Nat.mul_le_mul_right _ (by decide : 64 ≤ 128)).trans h

open Classical in
/-- Odd part thirty-five uses at most one part in 128 of the dyadic count
from the strict cutoff. -/
theorem mul_sum_odd_thirty_five_le_from_256 {m : ℕ}
    (hpower : PowerUpperBound 56 16) (hm : 256 ≤ m) :
    128 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 35, g n) ≤ g (2 ^ m) := by
  apply @mul_sum_fixed_odd_parts_le_from_256 m (· = 35) (fun _ => inferInstance) hpower hm
  intro q hq
  subst q
  exact ⟨4924, by decide, by decide, g_two_pow_mul_thirty_five_le⟩

open Classical in
/-- Odd parts thirty-three and thirty-five together use at most one part in
128 of the dyadic count from the strict cutoff. -/
theorem mul_sum_odd_thirty_three_or_thirty_five_le_from_256 {m : ℕ}
    (hpower : PowerUpperBound 56 16) (hm : 256 ≤ m) :
    128 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 33 ∨ oddPart n = 35, g n) ≤ g (2 ^ m) := by
  apply @mul_sum_fixed_odd_parts_le_from_256 m (fun q => q = 33 ∨ q = 35)
    (fun _ => inferInstance) hpower hm
  intro q hq
  rcases hq with rfl | rfl
  · exact ⟨4311, by decide, by decide, g_two_pow_mul_thirty_three_le⟩
  · exact ⟨4924, by decide, by decide, g_two_pow_mul_thirty_five_le⟩

open Classical in
/-- The effective 2-group upper bound supplies any fixed share for all
orders with odd part thirty-three, at sufficiently large exponents. -/
theorem eventually_mul_sum_odd_thirty_three_le {M C : ℕ}
    (hpower : PowerUpperBound M C) (L : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 33, g n) ≤ g (2 ^ m) := by
  have hhigh : ∀ᶠ m : ℕ in atTop, ∀ n, 0 < n → n < 2 ^ m → oddPart n ≤ 33 →
      oddPart n = 33 → max M 256 ≤ n.factorization 2 →
      (2 * L) * 2 ^ m * g n ≤ g (2 ^ m) := by
    refine eventually_atTop.2 ⟨2 * L * C, ?_⟩
    intro m hm n _ hnm _ hn ha
    have heq : 2 ^ n.factorization 2 * 33 = n := hn ▸ two_pow_mul_oddPart n
    have hbudget : (2 * L) * C ≤ 2 ^ m := hm.trans (Nat.lt_two_pow_self (n := m)).le
    rw [← heq] at hnm ⊢
    exact mul_odd_thirty_three_order_count_le hpower
      ((le_max_left _ _).trans (ha.trans (Nat.le_succ _))) ((le_max_right _ _).trans ha) hbudget hnm
  have h := eventually_mul_sum_bounded_odd_parts_le (fun q => q = 33) 33 (max M 256) L hhigh
  simpa only [show ∀ q : ℕ, q ≤ 33 ∧ q = 33 ↔ q = 33 from fun q =>
    ⟨And.right, fun hq => ⟨hq.le, hq⟩⟩] using h

end Erdos1160

/--
info: 'Erdos1160.eventually_mul_sum_odd_thirty_three_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eventually_mul_sum_odd_thirty_three_le

/-- info: 'Erdos1160.mul_sum_odd_thirty_three_le_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_odd_thirty_three_le_from_256

/-- info: 'Erdos1160.mul_sum_odd_thirty_five_le_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_odd_thirty_five_le_from_256

/-- info: 'Erdos1160.mul_sum_odd_thirty_three_or_thirty_five_le_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_odd_thirty_three_or_thirty_five_le_from_256
