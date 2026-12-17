module

public import Erdos1160.OddTwentyOneNonsolvableCoreCount
public import Erdos1160.OddTwentyOneSolvableTail

import Mathlib.Tactic.Ring

/-!
# The effective per-order count at odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

/-- Combining the three solvable tower cases with the nonsolvable
quotients gives the per-order comparison from exponent 256. -/
theorem mul_odd_twenty_one_order_le {M C a m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 8 * L * C ≤ 2 ^ m) (hn : 2 ^ a * 21 < 2 ^ m) :
    L * 2 ^ m * g (2 ^ a * 21) ≤ g (2 ^ m) := by
  have hbudget4 : 4 * L * C ≤ 2 ^ m :=
    (Nat.mul_le_mul_right C (Nat.mul_le_mul_right L (by decide : 4 ≤ 8))).trans hbudget
  have hbudget8 : 2 * (4 * L) * C ≤ 2 ^ m := calc
    _ = 8 * L * C := by ring
    _ ≤ _ := hbudget
  have hsolv := mul_odd_twenty_one_solvable_order_le (L := 4 * L) hpower hm hM hbudget4 hn
  have hnonsolv := mul_odd_twenty_one_nonsolvable_count_le (L := 4 * L) hpower hm hM hbudget8 hn
  have hmul (x : ℕ) : 4 * L * 2 ^ m * x = 4 * (L * 2 ^ m * x) := by ring
  rw [hmul] at hsolv hnonsolv
  rw [g_eq_solvable_add_nonsolvable, Nat.mul_add]
  omega

end Erdos1160

/-- info: 'Erdos1160.mul_odd_twenty_one_order_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_twenty_one_order_le
