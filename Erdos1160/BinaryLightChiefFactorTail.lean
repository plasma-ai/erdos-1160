module

public import Erdos1160.ChiefFactorEnvelopeBudget
public import Erdos1160.ChiefFactorLogBound
public import Erdos1160.HigmanBound
public import Erdos1160.OddParts
public import Erdos1160.SolvableChiefFactorEnvelope

import Mathlib.Tactic.Ring

/-!
# The odd-part allowance below the binary exponent cutoff
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem mul_sum_binary_lightRange_le_of_chiefFactorEnvelope {m : ℕ} (hm : 256 ≤ m)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ n, P n → 7 * n.factorization 2 ≤ 5 * m)
    (f : ℕ → ℕ)
    (hcount : ∀ n, 0 < n → n < 2 ^ m → 17 ≤ oddPart n →
      P n → f n ≤ n * chiefFactorEnvelope n) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ P n, f n) ≤
      g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ P n
  have hcard : S.card ≤ 2 ^ m := (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  have hpow := higman_lower_bound (by omega : 7 ≤ m)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, 64 * 2 ^ m * f n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hn', hodd, hbinary⟩ := mem_filter.mp hn
      obtain ⟨hn0, hnm⟩ := mem_Ico.mp hn'
      have hq := odd_oddPart (show n ≠ 0 by omega)
      have hlt : 2 ^ n.factorization 2 * oddPart n < 2 ^ m := by rwa [two_pow_mul_oddPart]
      have hlog := chiefFactorEnvelope_log_le_of_lt_two_pow hq hlt
      rw [two_pow_mul_oddPart] at hlog
      have hEpos : (0 : ℝ) < chiefFactorEnvelope n := by
        exact_mod_cast chiefFactorEnvelope_pos (by omega : 0 < n)
      have hbudget := chiefFactorEnvelope_mul_pow_le_higman_of_log_bound_wide hm (hP n hbinary) hEpos
        (by convert hlog using 1; ring)
      have hbudgetNat : 2 ^ (2 * m + 6) * chiefFactorEnvelope n ≤ g (2 ^ m) := by
        exact_mod_cast hbudget.trans hpow
      calc
        _ ≤ 64 * 2 ^ m * (n * chiefFactorEnvelope n) :=
          Nat.mul_le_mul_left _ (hcount n (by omega) hnm hodd hbinary)
        _ ≤ 64 * 2 ^ m * (2 ^ m * chiefFactorEnvelope n) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hnm.le)
        _ = 2 ^ (2 * m + 6) * chiefFactorEnvelope n := by
          rw [show 2 * m + 6 = m + m + 6 by omega, pow_add, pow_add]
          norm_num
          ring
        _ ≤ _ := hbudgetNat
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

/-- A bound by the chief-factor envelope times the order fits a
sixty-fourth of the comparison for the orders in this range. -/
theorem mul_sum_binary_light_le_of_chiefFactorEnvelope {m : ℕ} (hm : 256 ≤ m)
    (f : ℕ → ℕ)
    (hcount : ∀ n, 0 < n → n < 2 ^ m → 17 ≤ oddPart n →
      3 * n.factorization 2 ≤ 2 * m → f n ≤ n * chiefFactorEnvelope n) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 3 * n.factorization 2 ≤ 2 * m, f n) ≤
      g (2 ^ m) :=
  mul_sum_binary_lightRange_le_of_chiefFactorEnvelope hm
    (fun n => 3 * n.factorization 2 ≤ 2 * m) (fun _ h => by omega) f hcount

/-- A bound by the chief-factor envelope times the order fits a
sixty-fourth of the comparison for the wider light range. -/
theorem mul_sum_binary_light_le_of_chiefFactorEnvelope_wide {m : ℕ} (hm : 256 ≤ m)
    (f : ℕ → ℕ)
    (hcount : ∀ n, 0 < n → n < 2 ^ m → 17 ≤ oddPart n →
      7 * n.factorization 2 ≤ 5 * m → f n ≤ n * chiefFactorEnvelope n) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m, f n) ≤
      g (2 ^ m) :=
  mul_sum_binary_lightRange_le_of_chiefFactorEnvelope hm
    (fun n => 7 * n.factorization 2 ≤ 5 * m) (fun _ h => h) f hcount

/-- The chief-factor recurrence gives the weighted count for all solvable
groups in this range of orders. -/
theorem mul_sum_binary_light_solvable_le {m : ℕ} (hm : 256 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 3 * n.factorization 2 ≤ 2 * m,
      gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m) := by
  refine mul_sum_binary_light_le_of_chiefFactorEnvelope hm _ fun n hn _ _ _ => ?_
  calc
    _ ≤ chiefFactorEnvelope n := gWith_solvable_le_chiefFactorEnvelope n hn
    _ = 1 * chiefFactorEnvelope n := (Nat.one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hn

/-- The chief-factor recurrence gives the weighted count for all solvable
groups in the wider range of orders. -/
theorem mul_sum_binary_light_solvable_le_wide {m : ℕ} (hm : 256 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m) := by
  refine mul_sum_binary_light_le_of_chiefFactorEnvelope_wide hm _ fun n hn _ _ _ => ?_
  calc
    _ ≤ chiefFactorEnvelope n := gWith_solvable_le_chiefFactorEnvelope n hn
    _ = 1 * chiefFactorEnvelope n := (Nat.one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hn

end Erdos1160

/-- info: 'Erdos1160.mul_sum_binary_light_solvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_light_solvable_le

/-- info: 'Erdos1160.mul_sum_binary_light_solvable_le_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_light_solvable_le_wide
