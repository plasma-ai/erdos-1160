module

public import Erdos1160.OddExtensionCostArithmetic

/-!
# A cubic comparison for the solvable odd-order recurrence
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The two-mass envelope is bounded by a cubic and a linear term in the total mass. -/
theorem oddOrderEnvelope_le_log_cubic {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    oddOrderEnvelope U V ≤ (U + V) ^ 3 / 15 + 3 / 2 * (U + V) := by
  have h₃ : 1 / (6 * oddOrderLogThreeLower ^ 2) ≤ (1 / 15 : ℝ) := by
    norm_num [oddOrderLogThreeLower]
  have h₅ : 1 / (6 * oddOrderLogFiveLower ^ 2) ≤ (1 / 32 : ℝ) := by
    norm_num [oddOrderLogFiveLower]
  calc
    _ ≤ U ^ 3 / 15 + (V ^ 3 + 9 * U * V ^ 2) / 32 + 3 / 2 * (U + V) := by
      unfold oddOrderEnvelope
      have hA := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ U ^ 3 by positivity)
      have hB := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ V ^ 3 + 9 * U * V ^ 2 by positivity)
      simpa only [mul_one_div, mul_assoc] using add_le_add (add_le_add hA hB) (le_refl (3 / 2 * (U + V)))
    _ ≤ _ := by
      nlinarith only [mul_nonneg hV (sq_nonneg (2 * U - V)),
        (show 0 ≤ U ^ 2 * V by positivity), (show 0 ≤ U * V ^ 2 by positivity),
        (show 0 ≤ V ^ 3 by positivity)]

/-- The solvable extension recurrence gives a cubic-logarithmic count. -/
theorem odd_solvable_count_le_log_cubic_of_recurrence
    (hrec : OddSolvableExtensionRecurrence) {n : ℕ} (hn : Odd n) :
    (gWith (fun G => Group.IsSolvable G) n : ℝ) ≤
      (2 : ℝ) ^ ((Real.logb 2 n) ^ 3 / 15 + 3 / 2 * Real.logb 2 n) := by
  have hn₀ : n ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd (0 : ℕ)) hn
  have hU : 0 ≤ oddOrderThreeMass n :=
    mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (by norm_num))
  have hV : 0 ≤ oddOrderOtherMass n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.ordCompl_pos 3 hn₀)
  have hm : oddOrderThreeMass n + oddOrderOtherMass n = Real.logb 2 n := by
    let q := ordCompl[3] n
    have hp : (3 : ℝ) ^ n.factorization 3 * (q : ℝ) = n := by
      exact_mod_cast Nat.ordProj_mul_ordCompl_eq_self n 3
    rw [← hp, Real.logb_mul (by positivity) (by exact_mod_cast (Nat.ordCompl_pos 3 hn₀).ne'),
      Real.logb_pow]
    rfl
  refine (odd_solvable_count_le_envelope hrec n hn).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [← hm]
  exact oddOrderEnvelope_le_log_cubic hU hV

/-- The needed fixed-quotient relator counts for solvable odd-order groups. -/
def OddElementaryRelatorFiberBound : Prop :=
  ∀ (p r : ℕ) (Q : FiniteGrp.{0}), p.Prime → p ≠ 2 → 0 < r →
    Odd (Nat.card Q) → Group.IsSolvable Q →
      (gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q))
        (p ^ r * Nat.card Q) : ℝ) ≤ (p : ℝ) ^ oddElementaryRelatorExponent (Nat.card Q) p r

/-- The relator fibre estimate suffices for the solvable count without an
assumption of solvability for all odd-order groups. -/
theorem odd_solvable_count_le_log_cubic_of_relator_fibers
    (hcount : OddElementaryRelatorFiberBound) {n : ℕ} (hn : Odd n) :
    (gWith (fun G => Group.IsSolvable G) n : ℝ) ≤
      (2 : ℝ) ^ ((Real.logb 2 n) ^ 3 / 15 + 3 / 2 * Real.logb 2 n) := by
  apply odd_solvable_count_le_log_cubic_of_recurrence _ hn
  apply oddSolvableExtensionRecurrence_of_fibers
  intro p r Q hp hp2 hr ho hsolv
  exact (hcount p r Q hp hp2 hr ho hsolv).trans (oddElementaryRelatorWeight_le_exp ho hp hp2)

end Erdos1160

/-- info: 'Erdos1160.odd_solvable_count_le_log_cubic_of_relator_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_solvable_count_le_log_cubic_of_relator_fibers
