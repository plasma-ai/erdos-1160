module

public import Erdos1160.FifteenChiefBounds9

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound206 : ChiefCostBound 206 3 :=
  chiefCostBound_edges [(2, 1), (103, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound103, SeedThirteen.chiefBound2, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound237 : ChiefCostBound 237 4 :=
  chiefCostBound_edges [(3, 1), (79, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound79, SeedThirteen.chiefBound3, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound309 : ChiefCostBound 309 4 :=
  chiefCostBound_edges [(3, 1), (103, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound103, SeedThirteen.chiefBound3, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound355 : ChiefCostBound 355 76 :=
  chiefCostBound_edges [(5, 1), (71, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound71, SeedThirteen.chiefBound5, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound365 : ChiefCostBound 365 78 :=
  chiefCostBound_edges [(5, 1), (73, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound73, SeedThirteen.chiefBound5, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound412 : ChiefCostBound 412 121 :=
  chiefCostBound_edges [(2, 3), (4, 1), (103, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound206, SeedFourteen.chiefBound103, SeedThirteen.chiefBound4, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound451 : ChiefCostBound 451 52 :=
  chiefCostBound_edges [(11, 1), (41, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound41, SeedThirteen.chiefBound11, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound474 : ChiefCostBound 474 28 :=
  chiefCostBound_edges [(2, 4), (3, 3), (79, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound237, SeedThirteen.chiefBound158, SeedThirteen.chiefBound6, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound481 : ChiefCostBound 481 50 :=
  chiefCostBound_edges [(13, 1), (37, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound37, SeedThirteen.chiefBound13, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound512 : ChiefCostBound 512 17900250981552788648560562897971839489 :=
  chiefCostBound_edges [(2, 190686502426271208143061249), (4, 520012328115503233), (8, 181515927617), (16, 4054049), (32, 2897), (64, 33), (128, 3), (256, 1), (512, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound256, SeedThirteen.chiefBound128, SeedThirteen.chiefBound64, SeedThirteen.chiefBound32, SeedThirteen.chiefBound16, SeedThirteen.chiefBound8, SeedThirteen.chiefBound4, SeedThirteen.chiefBound2, SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound584 : ChiefCostBound 584 2817 :=
  chiefCostBound_edges [(2, 91), (4, 3), (8, 1), (73, 33)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound292, SeedFourteen.chiefBound146, SeedThirteen.chiefBound73, SeedThirteen.chiefBound8, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound618 : ChiefCostBound 618 28 :=
  chiefCostBound_edges [(2, 4), (3, 3), (103, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound309, ordinaryChiefBound206, SeedThirteen.chiefBound6, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound710 : ChiefCostBound 710 532 :=
  chiefCostBound_edges [(2, 76), (5, 3), (71, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound355, SeedThirteen.chiefBound142, SeedThirteen.chiefBound10, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound712 : ChiefCostBound 712 3345 :=
  chiefCostBound_edges [(2, 107), (4, 3), (8, 1), (89, 33)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 89] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound356, SeedThirteen.chiefBound178, SeedThirteen.chiefBound89, SeedThirteen.chiefBound8, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound730 : ChiefCostBound 730 546 :=
  chiefCostBound_edges [(2, 78), (5, 3), (73, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound365, SeedFourteen.chiefBound146, SeedThirteen.chiefBound10, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound803 : ChiefCostBound 803 84 :=
  chiefCostBound_edges [(11, 1), (73, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [11, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound73, SeedThirteen.chiefBound11, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound820 : ChiefCostBound 820 20210 :=
  chiefCostBound_edges [(2, 322), (4, 46), (5, 59), (41, 23)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound410, SeedFourteen.chiefBound205, SeedThirteen.chiefBound164, SeedThirteen.chiefBound20, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound824 : ChiefCostBound 824 3807 :=
  chiefCostBound_edges [(2, 121), (4, 3), (8, 1), (103, 33)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound412, ordinaryChiefBound206, SeedFourteen.chiefBound103, SeedThirteen.chiefBound8, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound856 : ChiefCostBound 856 3939 :=
  chiefCostBound_edges [(2, 125), (4, 3), (8, 1), (107, 33)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 107] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound428, SeedFourteen.chiefBound214, SeedFourteen.chiefBound107, SeedThirteen.chiefBound8, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound902 : ChiefCostBound 902 364 :=
  chiefCostBound_edges [(2, 52), (11, 3), (41, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound451, SeedThirteen.chiefBound82, SeedThirteen.chiefBound22, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound948 : ChiefCostBound 948 1644 :=
  chiefCostBound_edges [(2, 28), (4, 4), (3, 97), (79, 21)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound474, ordinaryChiefBound237, SeedThirteen.chiefBound316, SeedThirteen.chiefBound12, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound962 : ChiefCostBound 962 350 :=
  chiefCostBound_edges [(2, 50), (13, 3), (37, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound481, SeedThirteen.chiefBound74, SeedThirteen.chiefBound26, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1065 : ChiefCostBound 1065 988 :=
  chiefCostBound_edges [(3, 76), (5, 4), (71, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound355, SeedThirteen.chiefBound213, SeedThirteen.chiefBound15, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1185 : ChiefCostBound 1185 1092 :=
  chiefCostBound_edges [(3, 84), (5, 4), (79, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound395, ordinaryChiefBound237, SeedThirteen.chiefBound15, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
