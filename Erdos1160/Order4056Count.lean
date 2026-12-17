module

public import Erdos1160.MixedPrimeSquareSylowCounts

import Erdos1160.OrderTwentyFourTight

/-!
# The group count at order 4056
-/

@[expose] public section

namespace Erdos1160

/-- The normal Sylow thirteen subgroup gives at most 30,916,214,784 classes at order 4056. -/
theorem g_order4056_le : g 4056 ≤ 30916214784 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact g_prime_sq_mul_prime_pow_mul_prime_le_of_unique_sylow_count
    (p := 13) (q := 2) (r := 3) (a := 3) (B := 32) (C := 26208) (M := 18)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    g_twenty_four_le_eighteen

end Erdos1160

/-- info: 'Erdos1160.g_order4056_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order4056_le
