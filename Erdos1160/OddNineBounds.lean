module

public import Erdos1160.OddNineRanks
public import Erdos1160.PrimeBinaryRanks

import all Erdos1160.OddNineRanks
import all Erdos1160.PrimeBinaryCover
import all Erdos1160.PrimeBinaryRanks
import Erdos1160.Order12288Count
import Erdos1160.Order24576Count

/-!
# Comparisons for orders with odd part nine

Use separate kernel counts by rank for the two intermediate sizes.
At smaller sizes the bound for order 1024 suffices, and a kernel of
order 8192 occurs only with a quotient of order eighteen.
-/

@[expose] public section

open Finset

namespace Erdos1160.OddNine

open PrimeBinary

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

private theorem bounds {a : ℕ} (ha : a ≤ 14) : RankBounds a PrimeBinary.smallKernelCap :=
  fun _ _ _ r _ hr => PrimeBinary.small_kernel_cap (by omega) r hr

theorem strict36864 : g 36864 < g (2 ^ 16) := by
  have h := count_le (a := 12) (D := 3 ^ 8) (by decide) (bounds (by decide))
    binary_twelve order12288_count_le (by decide) (by decide +kernel)
  exact lt_of_le_of_lt h (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 16))

theorem strict73728 : g 73728 < g (2 ^ 17) := by
  have h := count_le (a := 13) (D := 3 ^ 8) (by decide) (bounds (by decide))
    binary_thirteen order24576_count_le (by decide) (by decide +kernel)
  exact lt_of_le_of_lt h (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 17))

theorem strict147456 : g 147456 < g (2 ^ 18) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := count_le (a := 14) (D := 3 ^ 9) (by decide) (bounds (by decide))
    binary_fourteen_rank (fourteen_le (by decide : 3 ≠ 2)) (by decide) (by decide +kernel)
  exact lt_of_le_of_lt h (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 18))

end Erdos1160.OddNine

/-- info: 'Erdos1160.OddNine.strict36864' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.OddNine.strict36864

/-- info: 'Erdos1160.OddNine.strict73728' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.OddNine.strict73728

/-- info: 'Erdos1160.OddNine.strict147456' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.OddNine.strict147456
