module

public import Erdos1160.Hypotheses
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Higman exponent gaps for solvable groups of odd part nine or fifteen

The extension weights are compared with the Higman gap at the kernel exponent
and the first power of two above the group order.
-/

@[expose] public section

namespace Erdos1160

/-- The part of the extension weight depending on the kernel exponent `k` and
the 2-part exponent `b` of the quotient. -/
def solvableOddCoreWeight (b k : ℕ) : ℕ :=
  min b 2 * (k ^ 2 / 2) + (4 + 2 ^ b * min b 2) * k

theorem solvableOddCoreWeight_mono (b : ℕ) : Monotone (solvableOddCoreWeight b) := by
  intro n k hnk
  unfold solvableOddCoreWeight
  gcongr

/-- When the quotient 2-part has exponent at most four, the Higman gap
absorbs the extension weight, the budget exponent and the length of the sum. -/
theorem solvableOddCoreWeight_le_higman_gap {b k E : ℕ}
    (hb : b ≤ 4) (hk : 90 ≤ k) (hE : E ≤ k) :
    (solvableOddCoreWeight b k : ℝ) + (E : ℝ) + (b : ℝ) + 1 ≤
      higmanExponent (k + b + 4) - higmanExponent (k + 1) := by
  have hk' : (90 : ℝ) ≤ k := by exact_mod_cast hk
  have hE' : (E : ℝ) ≤ k := by exact_mod_cast hE
  have hhalf : (2 : ℝ) * ((k ^ 2 / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact_mod_cast (Nat.mul_div_le (k ^ 2) 2)
  have hquad := mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hk')
  interval_cases b <;>
    norm_num [solvableOddCoreWeight, Nat.min_def, higmanExponent] <;>
    nlinarith only [hk', hE', hhalf, hquad]

end Erdos1160

/-- info: 'Erdos1160.solvableOddCoreWeight_le_higman_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.solvableOddCoreWeight_le_higman_gap
