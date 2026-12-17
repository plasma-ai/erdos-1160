module

public import Erdos1160.FinitePrimePowerRemainder
import all Erdos1160.FinitePrimePowerRemainder
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# The ternary finite odd-order budgets from presentation counts
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

private def presentationExponent (e d : ℕ) : ℕ :=
  (e - d) * (d + 1).choose 2 + (d + 1) * (e - d).choose 2

private def presentationCap (e : ℕ) : ℕ :=
  (range (e + 1)).sup (presentationExponent e) + 4

private theorem presentationSum_le (e : ℕ) (he : e < 35) :
    (∑ d ∈ range (e + 1), 3 ^ presentationExponent e d) ≤ 3 ^ presentationCap e := by
  let B := (range (e + 1)).sup (presentationExponent e)
  calc
    _ ≤ ∑ _d ∈ range (e + 1), 3 ^ B :=
      sum_le_sum fun _ hd => Nat.pow_le_pow_right (by decide) (Finset.le_sup hd)
    _ = (e + 1) * 3 ^ B := by simp
    _ ≤ 3 ^ 4 * 3 ^ B := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [← pow_add, add_comm]; rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem presentationBudgetCertificate :
    ∀ e : Fin 35, e.val ∈ ternaryPowerBudgetExceptions →
      let m := max 27 (Nat.clog 2 (3 ^ e.val))
      1755 * presentationCap e.val + 41 * (12 * m ^ 2 + 21 * m + 324) < 82 * m ^ 3 := by
  decide +kernel

/-- The rank-specific presentation bounds imply the finite odd-order budget
for every exceptional power of three. -/
theorem ternaryPowerCountRemainder_of_presentation_bounds
    (hcount : ∀ e ∈ ternaryPowerBudgetExceptions,
      g (3 ^ e) ≤ ∑ d ∈ range (e + 1),
        3 ^ ((e - d) * (d + 1).choose 2 + (d + 1) * (e - d).choose 2)) :
    TernaryPowerCountRemainder := by
  intro e he
  have he35 : e < 35 := by
    simp only [ternaryPowerBudgetExceptions, Finset.mem_insert, Finset.mem_singleton] at he
    omega
  let m := max 27 (Nat.clog 2 (3 ^ e))
  let B := presentationCap e
  have hcert : 1755 * B + 41 * (12 * m ^ 2 + 21 * m + 324) < 82 * m ^ 3 :=
    presentationBudgetCertificate ⟨e, he35⟩ he
  have hcert' : (1755 : ℝ) * (B : ℝ) + 41 * (12 * (m : ℝ) ^ 2 + 21 * m + 324) <
      82 * (m : ℝ) ^ 3 := by
    exact_mod_cast hcert
  have hgap : (B : ℝ) * (65 / 41) < oddPrimePowerBudgetExponent m := by
    unfold oddPrimePowerBudgetExponent higmanExponent
    linarith only [hcert']
  have hpow : (3 : ℝ) ^ B = (2 : ℝ) ^ ((B : ℝ) * Real.logb 2 3) := by
    rw [← Real.logb_pow]
    exact (Real.rpow_logb (by norm_num) (by norm_num) (pow_pos (by norm_num) _)).symm
  have hnat : g (3 ^ e) ≤ 3 ^ B := (hcount e he).trans (presentationSum_le e he35)
  calc
    _ ≤ (3 : ℝ) ^ B := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ ((B : ℝ) * Real.logb 2 3) := hpow
    _ < _ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
      ((mul_le_mul_of_nonneg_left logb_three_lt.le (by positivity)).trans_lt hgap)

end Erdos1160

/-- info: 'Erdos1160.ternaryPowerCountRemainder_of_presentation_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ternaryPowerCountRemainder_of_presentation_bounds
