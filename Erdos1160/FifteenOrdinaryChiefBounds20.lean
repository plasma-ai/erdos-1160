module

public import Erdos1160.FifteenOrdinaryChiefBounds19

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound32760 : ChiefCostBound 32760 125583917121348 :=
  chiefCostBound_edges [(2, 307418539980), (4, 1064501188), (8, 21561148), (3, 157720026576), (9, 547134318), (5, 7308121302), (7, 5824721058), (13, 2874548454)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 5, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound16380, SeedThirteen.chiefBound8190, SeedThirteen.chiefBound4095, SeedFourteen.chiefBound10920, SeedThirteen.chiefBound3640, SeedThirteen.chiefBound6552, SeedThirteen.chiefBound4680, SeedThirteen.chiefBound2520, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
