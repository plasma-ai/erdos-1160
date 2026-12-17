module

public import Erdos1160.FifteenGeneratorCount
public import Erdos1160.FifteenTailWeight

@[expose] public section

namespace Erdos1160

/-- The nonsolvable odd-part-fifteen estimate follows from the effective
upper bound on the number of two-groups. -/
theorem nonsolvableNineFifteenBound_of_powerUpperBound {M C : ℕ}
    (hpower : PowerUpperBound M C) :
    NonsolvableNineFifteenBound (max (M + 6) (max 132 (C + 7))) :=
  nonsolvableNineFifteenBound_of_two_kernel_weights hpower
    gWith_nonsolvable_two_pow_mul_fifteen_le_involutive_weights

end Erdos1160

/-- info: 'Erdos1160.nonsolvableNineFifteenBound_of_powerUpperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonsolvableNineFifteenBound_of_powerUpperBound
