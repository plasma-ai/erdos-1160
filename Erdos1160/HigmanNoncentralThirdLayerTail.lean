module

public import Erdos1160.HigmanNoncentralThirdLayerEffective
public import Erdos1160.HigmanRankOneThirdLayerEffective
public import Erdos1160.ThirdLayerLargePairingEffective

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- For n at least 256, the noncentral second-layer branch with third layer
of order two has nine bits of margin in the effective 2-group exponent. -/
theorem gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralSecondLayerAndThirdLayerOrderTwo (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 9) :=
  gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_of_rank_bounds n
    (gWith_largeThirdLayerPairing_le_effective n hn) (gWith_rankOneThirdLayerPairing_le_effective n hn)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralSecondLayerAndThirdLayerOrderTwo_le_effective
