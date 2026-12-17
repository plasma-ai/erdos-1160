module

public import Erdos1160.BoundedOddHallCoreCount

import Erdos1160.RegularPermutationCensus
import OddOrder.FeitThompson

/-! # Computable costs for bounded binary-core quotient counts -/

@[expose] public section

open Finset

namespace Erdos1160

local instance boundedOddQuotientCostPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem log2_le_clog_two {n : ℕ} : n.log2 ≤ Nat.clog 2 n := by
  by_cases hn : n = 0
  · simp [hn]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.log2_self_le hn).trans (Nat.le_pow_clog (by decide) n))

private theorem factorial_pow_le_two_pow (n k : ℕ) :
    n.factorial ^ k ≤ 2 ^ (Nat.clog 2 n * n * k) := by
  calc
    _ ≤ (n ^ n) ^ k := Nat.pow_le_pow_left (Nat.factorial_le_pow n) _
    _ ≤ ((2 ^ Nat.clog 2 n) ^ n) ^ k := by
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _) _
    _ = _ := by rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc]

/-- The number of bits for a uniform bound on all group classes in the original quotient range. -/
def boundedOddQuotientBits (Q : ℕ) : ℕ :=
  let N := 2 ^ Q * Q
  Nat.clog 2 (Q + 1) + Nat.clog 2 N * N * Nat.clog 2 N

theorem boundedOddHallCoefficient_le_two_pow_bits (Q : ℕ) :
    boundedOddHallCoefficient Q ≤ 2 ^ boundedOddQuotientBits Q := by
  let N := 2 ^ Q * Q
  let k := Nat.clog 2 N
  have hsup : (range (N + 1)).sup g ≤ 2 ^ (k * N * k) := by
    apply Finset.sup_le
    intro n hn
    have hN : n ≤ N := Nat.le_of_lt_succ (mem_range.mp hn)
    apply (g_le_regular_permutation_tuples n).trans
    apply (factorial_pow_le_two_pow n n.log2).trans
    apply Nat.pow_le_pow_right Nat.two_pos
    have hk := Nat.clog_mono_right 2 hN
    exact Nat.mul_le_mul (Nat.mul_le_mul hk hN) (log2_le_clog_two.trans hk)
  change (Q + 1) * (range (N + 1)).sup g ≤ 2 ^ (Nat.clog 2 (Q + 1) + k * N * k)
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) hsup

/-- The binary-core quotient acts faithfully on at most `Q` cosets. These bits
record a padded generator tuple and the possible binary exponents. -/
def boundedBinaryCoreQuotientBits (Q : ℕ) : ℕ :=
  Nat.clog 2 (Q + 1) + Nat.clog 2 Q * Q * (Q + Q.log2)

/-- A uniform marked-Sylow bound pays only for quotients with trivial binary core. -/
theorem gWith_bounded_binary_core_family_le_of_uniform_bits {a q Q : ℕ} (hq : Odd q) (hqQ : q ≤ Q)
    (C : FiniteGrp.{0} → Prop) (w : ℕ)
    (hfixed : ∀ (A D : FiniteGrp.{0}) (u : ℕ), Nat.card A = 2 ^ a → Nat.card D = 2 ^ u * q → u ≤ a → C D →
      gWith (fun E => ∃ g : E →* D, Function.Surjective g ∧ ∃ T : Sylow 2 E, Nonempty (A ≃* T)) (2 ^ a * q) ≤
        w) :
    gWith (HasBinaryCoreTerminalIn C) (2 ^ a * q) ≤
      g (2 ^ a) * (2 ^ boundedBinaryCoreQuotientBits Q * w) := by
  let b := Nat.clog 2 Q * Q * (Q + Q.log2)
  have hcount (u : ℕ) (hu : u ≤ q) :
      gWith (fun D => ∀ T : Sylow 2 D, T.normalCore = ⊥) (2 ^ u * q) ≤ 2 ^ b := by
    apply (gWith_binary_core_free_le_factorial_pow hq).trans
    apply (factorial_pow_le_two_pow q _).trans
    apply Nat.pow_le_pow_right Nat.two_pos
    have hlog : q.log2 ≤ Q.log2 :=
      (Nat.le_log2 (hq.pos.trans_le hqQ).ne').mpr ((Nat.log2_self_le hq.pos.ne').trans hqQ)
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.clog_mono_right 2 hqQ) hqQ)
      (Nat.add_le_add (hu.trans hqQ) ((primeFactorsList_length_le_log2 q).trans hlog))
  apply (gWith_bounded_binary_core_family_le_of_uniform_of_core_free_count hq hqQ C (2 ^ b) w hcount hfixed).trans
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  rw [boundedBinaryCoreQuotientBits, pow_add]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)

/-- A single conjugator records the odd Hall action, with a computable catalogue bound. -/
theorem gWith_bounded_odd_hall_core_le_bits {a q Q : ℕ} (hq : Odd q) (hqQ : q ≤ Q) :
    gWith (HasOddHallInBinaryCore q) (2 ^ a * q) ≤
      g (2 ^ a) * (2 ^ boundedBinaryCoreQuotientBits Q * (2 ^ (a ^ 2) * q ^ (2 * a))) := by
  apply gWith_bounded_binary_core_family_le_of_uniform_bits hq hqQ (fun D => ∃ H : Subgroup D, Nat.card H = q)
  rintro A D u hA hD hua ⟨H, hH⟩
  let : Group.IsSolvable H := OddOrder.feitThompson (G := H) (hH.symm ▸ hq)
  apply (gWith_le_of_fixed_sylow_two_and_solvable_hall_quotient A D hA hD hq hua H hH).trans
  have hbin : a * u + (a - u) ^ 2 ≤ a ^ 2 := by
    rw [pow_two, pow_two]
    calc
      _ ≤ a * u + a * (a - u) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
      _ = _ := by rw [← mul_add, show u + (a - u) = a by omega]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hbin)
    (Nat.pow_le_pow_right hq.pos (Nat.mul_le_mul_left 2 (Nat.sub_le ..)))

end Erdos1160
