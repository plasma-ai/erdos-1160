module

public import Erdos1160.SolvableOddCoreTail
public import Erdos1160.HallOddActionCover

/-!
# The complete solvable odd-nine and odd-fifteen tail
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The order-nine and order-fifteen action data give the common odd action cover. -/
theorem smallOddActionCover : SmallOddActionCover := by
  intro N H _ _ _ _ n q hq hN hH _
  obtain ⟨A, hA, hcover⟩ := exists_hall_odd_action_range_predicate hN hH hq
  exact ⟨fun f => A f.range, hA, fun _ _ h hP => Eq.mp (congrArg A h) hP, hcover⟩

/-- The effective 2-group upper bound controls the complete contribution of
solvable groups of odd part nine or fifteen. -/
theorem solvableNineFifteenBound_of_powerUpperBound {M C : ℕ} (hpower : PowerUpperBound M C) :
    SolvableNineFifteenBound (solvableNineFifteenKernelWeightCutoff M C 25) := by
  apply solvableNineFifteenBound_of_kernel_weights hpower
  intro q hq a
  exact gWith_solvable_odd_nine_or_fifteen_le_of_odd_action_cover smallOddActionCover
    (by simpa only [mem_insert, mem_singleton] using hq)

/-- At effective exponent 257 and constant at most sixteen, the complete
solvable odd-nine and odd-fifteen count fits the budget from exponent 262. -/
theorem solvableNineFifteenBound_of_powerUpperBound_257 {C : ℕ}
    (hpower : PowerUpperBound 257 C) (hC : C ≤ 16) : SolvableNineFifteenBound 262 := by
  apply solvableNineFifteenBound_of_kernel_weights_257 hpower hC
  intro q hq a
  exact gWith_solvable_odd_nine_or_fifteen_le_of_odd_action_cover smallOddActionCover
    (by simpa only [mem_insert, mem_singleton] using hq)

end Erdos1160

/-- info: 'Erdos1160.solvableNineFifteenBound_of_powerUpperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvableNineFifteenBound_of_powerUpperBound

/-- info: 'Erdos1160.solvableNineFifteenBound_of_powerUpperBound_257' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvableNineFifteenBound_of_powerUpperBound_257
