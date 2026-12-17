module

public import Erdos1160.HigmanSimsSingleExcessFiniteRemainder
public import Erdos1160.TruncatedPowerUpperBound

/-! # The coefficient-sixteen power bound after the single-excess exclusion -/

@[expose] public section

namespace Erdos1160

/-- The finite table and the residual seven-allowance census suffice for the
coefficient-sixteen power bound starting at threshold 56. -/
theorem powerUpperBound_56_sixteen_of_single_excess_finite
    (hU : TwoGroupCountsBelow 256)
    (h : ∀ n, 256≤n → n<30257213721 →
      (gWith (fun G => AtMostOneExcessMiddleRankRemainder n G ∧
        (12727508≤n → (Nat.card (Abelianization G)).log2=Group.rank G)) (2^n):ℝ)
        ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) : PowerUpperBound 56 16 :=
  powerUpperBound_56_16_of_truncated_table hU (powerUpperBound_257_sixteen_of_single_excess_finite h) le_rfl

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_56_sixteen_of_single_excess_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_56_sixteen_of_single_excess_finite
