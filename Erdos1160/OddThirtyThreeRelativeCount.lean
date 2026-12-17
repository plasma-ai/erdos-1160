module

public import Erdos1160.OddPartTwoPrimesRelativeCount

import Mathlib.Tactic.Ring

/-!
# Counting groups with odd part thirty-three from their Sylow two groups

Specialize the count for an odd prime times a prime power at three and eleven.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- A fixed Sylow two group at odd part thirty-three leaves one quadratic
action cost and a constant number of quotient types. -/
theorem g_two_pow_mul_thirty_three_le (a : ℕ) :
    g (2 ^ a * 33) ≤ g (2 ^ a) * 2 ^ (a ^ 2 + 4 * a + 4311) := by
  have h := g_two_pow_mul_odd_prime_times_prime_power_le (q := 33) (r := 3) (p := 11) (v := 1) a
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [show a ^ 2 + 2 * a * (1 + 1) = a ^ 2 + 4 * a by ring] at h
  have hcatalogue : 34 * (33 : ℕ).factorial ^ 35 ≤ 2 ^ 4311 := by
    calc
      _ ≤ 2 ^ 6 * (2 ^ 123) ^ 35 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [← pow_mul, ← pow_add]
  calc
    _ ≤ g (2 ^ a) * (34 * (33 : ℕ).factorial ^ 35 * 2 ^ (a ^ 2 + 4 * a)) := h
    _ ≤ g (2 ^ a) * (2 ^ 4311 * 2 ^ (a ^ 2 + 4 * a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcatalogue)
    _ = _ := by rw [← pow_add, Nat.add_comm 4311]

end Erdos1160

/-- info: 'Erdos1160.g_two_pow_mul_thirty_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_mul_thirty_three_le
