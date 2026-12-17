module

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

meta import Lean.Elab.Tactic.Omega

/-!
# The real-valued cubic formula for choosing three elements
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem cast_choose_three (d : ℕ) :
    (d.choose 3 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6 := by
  by_cases hd : 2 ≤ d
  · have hNat : 6 * d.choose 3 = (d - 2) * ((d - 1) * d) := by
      calc
        6 * d.choose 3 = d.descFactorial 3 := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
          rfl
        _ = (d - 2) * ((d - 1) * d) := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, Nat.descFactorial_succ,
            show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
    have hc : 6 * (d.choose 3 : ℝ) =
        (↑((d - 2) * ((d - 1) * d) : ℕ) : ℝ) := by exact_mod_cast hNat
    push_cast [Nat.cast_sub hd, Nat.cast_sub (show 1 ≤ d by omega)] at hc
    linarith only [hc]
  · have h := show d = 0 ∨ d = 1 by omega
    rcases h with rfl | rfl <;> norm_num [Nat.choose]

end Erdos1160.Higman
