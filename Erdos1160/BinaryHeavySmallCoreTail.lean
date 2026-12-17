module

public import Erdos1160.BinaryCoreSylowCosetBound
public import Erdos1160.BinaryHeavySmallCoreCoefficient
public import Erdos1160.HigmanBound
public import Erdos1160.OddParts

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The binary-heavy allowance for quotients with a small binary part
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- At order `n`, the core quotient has binary exponent at most twice the
binary logarithm floor of the odd part plus one. -/
def HasSmallBinaryCoreQuotientAt (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasSmallTwoPartCoreQuotient (2 * (oddPart n).log2 + 1) G

local instance binaryHeavySmallCoreTailPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A triple of Sylow conjugates with trivial intersection in the core
quotient puts the group in the class counted here. -/
theorem hasSmallBinaryCoreQuotientAt_of_three_sylow_conjugates {G : FiniteGrp.{0}}
    {n : ℕ} (hn : 0 < n) (hG : Nat.card G = n) (T : Sylow 2 G)
    (P : Sylow 2 (G ⧸ T.normalCore)) (x y : G ⧸ T.normalCore)
    (h : (P : Subgroup (G ⧸ T.normalCore)) ⊓ P.toSubgroup.map (MulAut.conj x).toMonoidHom ⊓
      P.toSubgroup.map (MulAut.conj y).toMonoidHom = ⊥) :
    HasSmallBinaryCoreQuotientAt n G := by
  have hq := odd_oddPart hn.ne'
  have hcard : Nat.card G = 2 ^ n.factorization 2 * oddPart n :=
    hG.trans (two_pow_mul_oddPart n).symm
  obtain ⟨u, _, hQ, _⟩ := exists_card_sylow_core_quotient T hcard hq.not_two_dvd_nat
  have hu := exponent_le_two_log2_add_one_of_trivial_three_sylow_conjugates hQ hq P x y h
  refine ⟨T, ?_⟩
  rw [hQ, Nat.factorization_mul (Nat.two_pow_pos u).ne' hq.pos.ne', Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat, add_zero]
  exact hu

private theorem mul_binary_heavy_restricted_core_order_count_le (f F : ℕ → ℕ) {M C L m n : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2))
    (hbudget : L * C ≤ 2 ^ m)
    (hstruct : ∀ a q, Odd q → f (2 ^ a * q) ≤ g (2 ^ a) *
      ∑ u ∈ range (min a (2 * q.log2 + 1) + 1), F (2 ^ u * q) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length))
    (hcount : ∀ k, 0 < k → F k ≤ k * chiefFactorEnvelope k)
    (hn : 0 < n) (hnm : n < 2 ^ m) (hs : 165 ≤ (oddPart n).log2)
    (hheavy : 5 * m < 7 * n.factorization 2) :
    L * 2 ^ m * f n ≤ g (2 ^ m) := by
  let a := n.factorization 2
  let q := oddPart n
  have hq := odd_oddPart hn.ne'
  have heq : 2 ^ a * q = n := two_pow_mul_oddPart n
  have hstep : a + q.log2 < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2 : ℕ) by decide)).mp
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_lt (heq.symm ▸ hnm)
  have hs' : 165 ≤ q.log2 := hs
  have hm : 7 ≤ m := by omega
  have hheavy' : 5 * m < 7 * a := hheavy
  have ha : M ≤ a + 1 := hM.trans (max_le (by omega) (by omega))
  let K : ℕ := ∑ u ∈ range (min a (2 * q.log2 + 1) + 1), F (2 ^ u * q) *
    2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length)
  have hbound : f n ≤ g (2 ^ a) * K := by
    have h := hstruct a q hq
    rwa [heq] at h
  have hcoef := binary_heavy_restricted_core_coefficient_le F hq hs (heq.symm ▸ hnm) hheavy hcount
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hrealCount : (f n : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent m - 2 * (m : ℝ)) := by
    calc
      _ ≤ (g (2 ^ a) : ℝ) * K := by exact_mod_cast hbound
      _ ≤ (C * (2 : ℝ) ^ (higmanExponent (a + 1) - (a : ℝ))) *
          (2 : ℝ) ^ (higmanExponent m - higmanExponent (a + 1) - 2 * m) :=
        mul_le_mul (hpower a ha) hcoef (by positivity) (by positivity)
      _ = C * (2 : ℝ) ^ (higmanExponent m - (a : ℝ) - 2 * m) := by
        rw [mul_assoc, ← Real.rpow_add htwo]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by linarith only [Nat.cast_nonneg (α := ℝ) a]))
        (by positivity)
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hreal : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * f n ≤ g (2 ^ m) := by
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
      _ ≤ _ := higman_lower_bound hm
  rw [Real.rpow_natCast] at hreal
  exact_mod_cast hreal

/-- A restricted binary-core census fits a fixed share in the
binary-heavy range with large odd part. -/
theorem mul_sum_binary_heavy_restricted_core_le (f F : ℕ → ℕ) {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2))
    (hbudget : L * C ≤ 2 ^ m)
    (hstruct : ∀ a q, Odd q → f (2 ^ a * q) ≤ g (2 ^ a) *
      ∑ u ∈ range (min a (2 * q.log2 + 1) + 1), F (2 ^ u * q) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length))
    (hcount : ∀ k, 0 < k → F k ≤ k * chiefFactorEnvelope k) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      f n) ≤ g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2
  have hsize : S.card ≤ 2 ^ m := (card_filter_le _ _).trans (by
    rw [Nat.card_Ico]
    exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, L * 2 ^ m * f n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hnI, hs, hheavy⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnm⟩ := mem_Ico.mp hnI
      exact mul_binary_heavy_restricted_core_order_count_le f F hpower hM hbudget hstruct hcount
        (by omega) hnm hs hheavy
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hsize

/-- The classes with a small binary core quotient fit a fixed share in the
binary-heavy range with large odd part. -/
theorem mul_sum_binary_heavy_small_core_classes_le_of_power_cutoff {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2))
    (hbudget : L * C ≤ 2 ^ m)
    (hcount : ∀ k, 0 < k → g k ≤ k * chiefFactorEnvelope k) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSmallBinaryCoreQuotientAt n) n) ≤ g (2 ^ m) := by
  refine mul_sum_binary_heavy_restricted_core_le (fun n => gWith (HasSmallBinaryCoreQuotientAt n) n) g
    hpower hM hbudget ?_ hcount
  intro a q hq
  change gWith (HasSmallTwoPartCoreQuotient (2 * (oddPart (2 ^ a * q)).log2 + 1)) (2 ^ a * q) ≤ _
  rw [show oddPart (2 ^ a * q) = q from Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two hq.not_two_dvd_nat]
  exact gWith_small_two_part_core_quotient_le hq

/-- The small core quotient count at the original cutoff. -/
theorem mul_sum_binary_heavy_small_core_classes_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ 1001)
    (hm : 1400 ≤ m) (hbudget : L * C ≤ 2 ^ m)
    (hcount : ∀ k, 0 < k → g k ≤ k * chiefFactorEnvelope k) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSmallBinaryCoreQuotientAt n) n) ≤ g (2 ^ m) :=
  mul_sum_binary_heavy_small_core_classes_le_of_power_cutoff hpower
    ((show M ≤ 5 * m / 7 + 2 by omega).trans (le_max_right _ _)) hbudget hcount

end Erdos1160

/-- info: 'Erdos1160.mul_sum_binary_heavy_small_core_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_heavy_small_core_classes_le
