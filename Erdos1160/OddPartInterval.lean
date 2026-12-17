module

public import Erdos1160.SmallOddPartPointwiseJoin

/-! # Extending a finite range of comparisons at one odd part -/

@[expose] public section

namespace Erdos1160

/-- For orders with odd part `u`, compare at the first available exponent
when `a < lo` and at `a` otherwise. Monotonicity handles both endpoints. -/
theorem strict_of_odd_part_bounds {u b lo hi a m : ℕ} (hu : 2 ^ b < u)
    (hlo : lo ≤ hi) (ha : a ≤ hi) (hm : lo + (b + 1) ≤ m) (hn : 2 ^ a * u ≤ 2 ^ m)
    (h : ∀ i, lo ≤ i → i ≤ hi → g (2 ^ i * u) < g (2 ^ (i + (b + 1)))) :
    g (2 ^ a * u) < g (2 ^ m) := by
  have hlt : 2 ^ (a + b) < 2 ^ m := by
    rw [pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hu (Nat.two_pow_pos a)) hn
  have he := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hlt
  exact lt_of_le_of_lt (g_two_pow_mul_mono_left u (le_max_left a lo))
    ((h (max a lo) (le_max_right _ _) (max_le ha hlo)).trans_le (g_pow_mono (by omega)))

end Erdos1160

/-- info: 'Erdos1160.strict_of_odd_part_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.strict_of_odd_part_bounds
