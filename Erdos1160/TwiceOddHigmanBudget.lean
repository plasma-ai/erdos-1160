module

public import Erdos1160.OddOrderPointwise
import all Erdos1160.FinitePrimePowerRemainder
import all Erdos1160.OddFifteenPointwise
import all Erdos1160.OddMixedPointwiseMiddle
import all Erdos1160.OddPrimePowerPointwise
import Erdos1160.PowerMonotone
import OddOrder.FeitThompson

/-!
# Higman comparison with a square weight on odd orders

The Higman lower bound at `2^(m+1)` absorbs the square of the odd
order in the count up to `2^m`. The bound leaves a factor of 128 at
`2^(m+2)` from exponent eleven onward.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

private theorem higmanExponent_add_reserve_le_succ {m : ℕ} (hm : 16 ≤ m) :
    7 + 2 * (m : ℝ) + higmanExponent m ≤ higmanExponent (m + 1) := by
  have hx : 0 ≤ (m : ℝ) - 16 := sub_nonneg.mpr (by exact_mod_cast hm)
  have h :
      higmanExponent (m + 1) - (7 + 2 * (m : ℝ) + higmanExponent m) =
        2 / 9 * ((m : ℝ) - 16) ^ 2 + 40 / 9 * ((m : ℝ) - 16) + 191 / 27 := by
    unfold higmanExponent
    push_cast
    ring
  rw [← sub_nonneg, h]
  positivity

private theorem mul_sq_mul_g_le_of_exponent {q m k r : ℕ} {B : ℝ} (hq : q ≤ 2 ^ m)
    (hk : 7 ≤ k) (hcount : (g q : ℝ) ≤ (2 : ℝ) ^ B)
    (hgap : (r : ℝ) + 2 * (m : ℝ) + B ≤ higmanExponent k) :
    2 ^ r * (q ^ 2 * g q) ≤ g (2 ^ k) := by
  have hq₂ : q ^ 2 ≤ 2 ^ (2 * m) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hq _
  have hreal : ((2 ^ r * (q ^ 2 * g q) : ℕ) : ℝ) ≤ g (2 ^ k) := calc
    _ ≤ (2 : ℝ) ^ r * (2 ^ (2 * m : ℕ) * 2 ^ B) := by
      push_cast
      gcongr
      exact_mod_cast hq₂
    _ = (2 : ℝ) ^ ((r : ℝ) + 2 * (m : ℝ) + B) := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 * m), ← Real.rpow_natCast (2 : ℝ) r,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      push_cast
      rw [add_assoc]
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap).trans (higman_lower_bound hk)
  exact_mod_cast hreal

private theorem g_odd_le_higman_rpow {q m : ℕ} (hodd : Odd q) (hq : q ≤ 2 ^ m)
    (hm : 27 ≤ m) : (g q : ℝ) ≤ (2 : ℝ) ^ higmanExponent m := by
  classical
  have hlt : q < 2 ^ m := hq.lt_of_ne fun heq =>
    hodd.not_two_dvd_nat (heq ▸ dvd_pow_self 2 (by omega : m ≠ 0))
  have hmember : q ∈ (Ico 1 (2 ^ m)).filter Odd :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hodd.pos, hlt⟩, hodd⟩
  have hsingle : (g q : ℝ) ≤ ∑ k ∈ Ico 1 (2 ^ m) with Odd k, (g k : ℝ) :=
    single_le_sum (fun k _ => Nat.cast_nonneg (g k)) hmember
  have hbudget := odd_orders_bound_higman_of_prime_power_budget hm
    (oddPrimePowerHigmanBound_of_ternary_remainder ternaryPowerCountRemainder_proved)
    (mixedOddOrderCountBound_of_relator_fibers
      (fun G ho => OddOrder.feitThompson (G := G) ho) oddElementaryRelatorFiberBound)
  linarith only [hsingle, hbudget, Nat.cast_nonneg (α := ℝ) (g q)]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 5000000 in
private theorem twiceOddMiddleCertificate (m : ℕ) (hm : 16 ≤ m) (hm' : m ≤ 26) :
    2 ^ (7 + 2 * m + max (middleHigmanBits m) (ternaryDyadicExponent m)) ≤
      Higman.higmanLowerBoundEval (m + 1) := by
  interval_cases m <;> decide +kernel

private theorem mul_sq_mul_g_le_of_middleBits {q m : ℕ} (hq : q ≤ 2 ^ m)
    (hm : 16 ≤ m) (hm' : m ≤ 26)
    (hcap : g q ≤ 2 ^ max (middleHigmanBits m) (ternaryDyadicExponent m)) :
    128 * (q ^ 2 * g q) ≤ g (2 ^ (m + 1)) := by
  calc
    _ ≤ 2 ^ 7 * (2 ^ (2 * m) * 2 ^ max (middleHigmanBits m) (ternaryDyadicExponent m)) := by
      apply Nat.mul_le_mul_left 128 (Nat.mul_le_mul ?_ hcap)
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hq _
    _ ≤ Higman.higmanLowerBoundEval (m + 1) := by
      rw [← mul_assoc, ← pow_add, ← pow_add]
      exact twiceOddMiddleCertificate m hm hm'
    _ ≤ _ := Higman.higmanLowerBoundEval_le _

private theorem g_odd_le_middleBits {q m : ℕ} (hodd : Odd q) (hq : q ≤ 2 ^ m)
    (hm : 16 ≤ m) (hm' : m ≤ 26) :
    g q ≤ 2 ^ max (middleHigmanBits m) (ternaryDyadicExponent m) := by
  by_cases hq₁ : q = 1
  · rw [hq₁, g_one]
    exact Nat.two_pow_pos _
  by_cases hp : IsPrimePow q
  · obtain ⟨p, e, hprime, he, rfl⟩ := (isPrimePow_nat_iff q).mp hp
    have hp₂ : p ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ dvd_pow_self p he.ne')
    by_cases hp₅ : 5 ≤ p
    · have hL : (2 : ℝ) ≤ Real.logb 2 p := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_two]
        norm_num
        exact_mod_cast (show 4 ≤ p by omega)
      have hL₂ : (24 : ℝ) / 6 ≤ Real.logb 2 (p : ℝ) ^ 2 := calc
        _ = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hL 2
      have hbound := prime_pow_le_of_exponent hprime
        (prime_pow_cubic_exponent_le hprime hq (by norm_num) hL₂)
      have hcap : m ^ 3 ≤ 24 * max (middleHigmanBits m) (ternaryDyadicExponent m) := by
        interval_cases m <;> decide +kernel
      have hcapR : (m : ℝ) ^ 3 ≤ 24 * (max (middleHigmanBits m) (ternaryDyadicExponent m) : ℕ) := by
        exact_mod_cast hcap
      have h := hbound.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        ((div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mpr (by linarith only [hcapR])))
      rw [Real.rpow_natCast] at h
      exact_mod_cast h
    have hp₄ : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hprime)
    have hp₃ : p = 3 := by have := hprime.two_le; omega
    subst p
    have he' : e < 17 := by
      by_contra! h
      have h₃ : (3 : ℕ) ^ 17 ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) h
      have h₂ : (2 : ℕ) ^ m ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hm'
      exact (by decide : ¬ (3 : ℕ) ^ 17 ≤ 2 ^ 26) (h₃.trans (hq.trans h₂))
    exact (g_three_pow_le_ternaryCountCap e).trans
      ((ternary_pointwise_certificate ⟨m, by omega⟩ ⟨e, he'⟩ hm hq).trans
        (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  exact (g_mixed_odd_le_middleHigmanBits (by have := hodd.pos; omega) hodd hp hq hm hm').trans
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))

private theorem mul_sq_mul_g_odd_le_g_two_pow_succ {q m : ℕ} (hodd : Odd q)
    (hq : q ≤ 2 ^ m) (hm : 16 ≤ m) : 128 * (q ^ 2 * g q) ≤ g (2 ^ (m + 1)) := by
  by_cases hm₂₇ : 27 ≤ m
  · exact mul_sq_mul_g_le_of_exponent (r := 7) hq (by omega)
      (g_odd_le_higman_rpow hodd hq hm₂₇) (higmanExponent_add_reserve_le_succ hm)
  exact mul_sq_mul_g_le_of_middleBits hq hm (by omega)
    (g_odd_le_middleBits hodd hq hm (by omega))

/-- The square-weighted odd-order counts up to `2^m` fit the Higman
comparison at `2^(m+1)` once `m ≥ 15`. -/
theorem sq_mul_g_odd_le_g_two_pow_succ {q m : ℕ} (hodd : Odd q) (hq : q ≤ 2 ^ m)
    (hm : 15 ≤ m) : q ^ 2 * g q ≤ g (2 ^ (m + 1)) := by
  rcases hm.eq_or_lt with rfl | hm'
  · simpa only [pow_zero, one_mul] using
      mul_sq_mul_g_le_of_exponent (r := 0) hq (by decide : 7 ≤ 16)
        (g_odd_le_fifteen_budget hodd hq) (by norm_num [higmanExponent])
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 128)).trans
    (mul_sq_mul_g_odd_le_g_two_pow_succ hodd hq (by omega))

private def oddKernelBudget (m : ℕ) : ℕ :=
  if m ≤ 10 then smallOddChiefBudget m else earlyOddBudget m

private theorem mul_sq_mul_g_odd_le_g_two_pow_add_two_early {q m : ℕ} (hq : Odd q)
    (hqm : q ≤ 2 ^ m) (hm : 9 ≤ m) (hm' : m ≤ 14) :
    128 * (q ^ 2 * g q) ≤ g (2 ^ (m + 2)) := by
  have hkernel : g q ≤ oddKernelBudget m := by
    unfold oddKernelBudget
    split
    · next h => exact g_odd_le_smallOddChiefBudget hq hqm (by omega) h
    · next h => exact g_odd_le_earlyOddBudget hq hqm (by omega) hm'
  have hcap : 128 * (2 ^ (2 * m) * oddKernelBudget m) ≤ Higman.higmanLowerBoundEval (m + 2) := by
    interval_cases m <;> decide +kernel
  have hq₂ : q ^ 2 ≤ 2 ^ (2 * m) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hqm _
  exact (Nat.mul_le_mul_left 128 (Nat.mul_le_mul hq₂ hkernel)).trans
    (hcap.trans (Higman.higmanLowerBoundEval_le _))

/-- If at least four divides the order, the Higman lower bound leaves a
factor of 128 after charging the square-weighted odd-order count. -/
theorem mul_sq_mul_g_odd_le_g_two_pow {a q m : ℕ} (hq : Odd q) (ha : 2 ≤ a)
    (hnm : 2 ^ a * q ≤ 2 ^ m) (hm : 11 ≤ m) :
    128 * (q ^ 2 * g q) ≤ g (2 ^ m) := by
  let k := m - 2
  have hk : k + 2 = m := by omega
  have hqk : q ≤ 2 ^ k := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ 2) _ (by decide)
    rw [← pow_add, show 2 + k = m by omega]
    exact (Nat.mul_le_mul_right q (Nat.pow_le_pow_right (by decide) ha)).trans hnm
  rw [← hk]
  by_cases hearly : k ≤ 14
  · exact mul_sq_mul_g_odd_le_g_two_pow_add_two_early hq hqk (by omega) hearly
  by_cases hk₁₅ : k = 15
  · rw [hk₁₅] at hqk ⊢
    exact mul_sq_mul_g_le_of_exponent (r := 7) hqk (by decide)
      (g_odd_le_fifteen_budget hq hqk) (by norm_num [higmanExponent])
  exact (mul_sq_mul_g_odd_le_g_two_pow_succ hq hqk (by omega)).trans (g_pow_mono (by omega))

end Erdos1160

/-- info: 'Erdos1160.sq_mul_g_odd_le_g_two_pow_succ' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sq_mul_g_odd_le_g_two_pow_succ

/-- info: 'Erdos1160.mul_sq_mul_g_odd_le_g_two_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sq_mul_g_odd_le_g_two_pow
