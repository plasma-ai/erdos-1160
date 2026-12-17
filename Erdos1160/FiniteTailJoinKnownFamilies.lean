module

public import Erdos1160.FiniteMixedEvenKnownFamilies
public import Erdos1160.FiniteTailJoin
public import Erdos1160.TruncatedPowerUpperBound

/-!
# The finite comparison after counting the known mixed-even families
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The uncovered mixed-even orders and classes needed below the specified
exponent. The small odd-part families have their own verified budgets. -/
def FiniteMixedEvenUncoveredBefore (T : ℕ) : Prop :=
  ∀ m, 49 ≤ m → m < T → FiniteMixedEvenUncoveredAt m

/-- The quarter-bit table and the effective power bound give the verified
small odd-part counts needed to recover the original mixed-even budget. -/
theorem finiteMixedEvenResidualBoundBefore_of_uncovered {C T : ℕ}
    (hU : TwoGroupCountsBelow 256) (hpower : PowerUpperBound 257 C) (hC : C ≤ 16)
    (hmixed : FiniteMixedEvenUncoveredBefore T) : FiniteMixedEvenResidualBoundBefore T :=
  fun m hm hmT => finiteMixedEvenResidualAt_of_uncovered
    (powerUpperBound_56_16_of_truncated_table hU hpower hC) (hmixed m hm hmT)

/-- Before exponent 262 the finite comparison needs only the uncovered
mixed-even classes, and afterward it needs the narrowed large odd-part
remainder in the remaining finite range. -/
theorem finiteCumulative_331_of_uncovered_residuals {C : ℕ}
    (hearly : FiniteCumulative 49) (hpower : PowerUpperBound 257 C) (hC : C ≤ 16)
    (hU : TwoGroupCountsBelow 256) (hpowers : OddPrimePowerHigmanBound)
    (hodd : MixedOddOrderCountBound) (hmixed : FiniteMixedEvenUncoveredBefore 262)
    (hlarge : ∀ m, 262 ≤ m → m < 331 → NarrowedLargeOddPartRemainderAt m) :
    FiniteCumulative 331 :=
  finiteCumulative_331_of_bounded_residuals hearly hpower hC hU hpowers hodd
    (finiteMixedEvenResidualBoundBefore_of_uncovered hU hpower hC hmixed) hlarge

/-- The uncovered mixed-even count before 262 and the narrowed large
odd-part remainder from 262 give the comparison from exponent seven. -/
theorem erdos_1160_sum_from_seven_of_uncovered_residuals (hhorn : HornCounts)
    (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCountsBelow 256)
    (hmixed : FiniteMixedEvenUncoveredBefore 262) (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : NarrowedLargeOddPartRemainderBound 262) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  have hnonab := nonabelianPowerBound_of_middleRank (M := 257) le_rfl hrank
  have hpower : PowerUpperBound 257 16 := powerUpperBound_of_nonabelian (by decide) hnonab
  exact erdos_1160_sum_from_seven_of_bounded_residuals hhorn hternary hodd hmid hU
    (finiteMixedEvenResidualBoundBefore_of_uncovered hU hpower le_rfl hmixed) hrank hlarge

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_uncovered_residuals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_uncovered_residuals
