module

public import Erdos1160.MixedOddThreeFixedSquarePrefix
public import Erdos1160.MixedOddThreeTotalBound

/-!
# The odd-part-three count at the earlier finite cutoff
-/

@[expose] public section

open Finset

namespace Erdos1160

set_option maxRecDepth 2048 in
/-- The fixed-square counts at core exponents at least 253 and the finite
prefix give the mixed budget from exponent 256. -/
theorem mixed_odd_three_bound_from_256 (hpower : PowerUpperBound 56 16) {m : ℕ} (hm : 256 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) := by
  refine mixed_odd_three_bound_of_core_counts (L := 253) (m := m) (by decide) ?_ ?_
  · intro n hn
    exact weighted_mixed_odd_three_classes_le_of_powerUpperBound_of_core_exponent hpower hn
      (by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ n))
  · refine Nat.le_trans (m := g (2 ^ 256)) ?_ (g_pow_mono hm)
    exact mixed_odd_three_fixed_square_prefix_252_le hpower

/-- The table-assisted effective 2-group estimate gives the full
odd-part-three budget from exponent 256. -/
theorem oddPartThreeBound_from_256_of_powerUpperBound (hpower : PowerUpperBound 56 16) :
    OddPartThreeBound 256 := by
  have hthree : (32 : ℕ) * 16 * 16 * 3 ^ (256 - 2) ≤ 4 ^ (256 - 2) :=
    three_pow_budget_mono (k₀ := 32) (by decide) (by decide)
  refine oddPartThreeBound_of_mixed_count hpower (by decide) (by decide) (by decide) hthree (fun m hm => ?_)
  exact (Nat.mul_le_mul_right _ (by decide : 32 ≤ 64)).trans (mixed_odd_three_bound_from_256 hpower hm)

end Erdos1160

/-- info: 'Erdos1160.oddPartThreeBound_from_256_of_powerUpperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddPartThreeBound_from_256_of_powerUpperBound
