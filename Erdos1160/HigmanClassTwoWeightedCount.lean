module

public import Erdos1160.HigmanClassTwoEffectiveNext
public import Erdos1160.HigmanClassTwoGeometricMiddle

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Even with a factor for every element of the group, the class-two count is
strictly below the total group count two exponents later. -/
theorem weighted_central_elementary_square_count_lt {n : ℕ} (hn : 8 ≤ n) :
    2 ^ n * gWith (fun G => HasCentralElementarySquares G) (2 ^ n) < g (2 ^ (n + 2)) := by
  by_cases h : n ≤ 24
  · exact weighted_central_elementary_square_count_lt_24 n hn h
  exact weighted_central_elementary_square_count_lt_from_25 (by omega)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.weighted_central_elementary_square_count_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.weighted_central_elementary_square_count_lt
