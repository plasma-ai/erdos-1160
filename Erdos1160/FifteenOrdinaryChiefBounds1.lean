module

public import Erdos1160.FifteenOrdinaryChiefBounds0

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound1236 : ChiefCostBound 1236 2028 :=
  chiefCostBound_edges [(2, 28), (4, 4), (3, 121), (103, 21)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound618, ordinaryChiefBound309, ordinaryChiefBound412, SeedThirteen.chiefBound12, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1290 : ChiefCostBound 1290 9360 :=
  chiefCostBound_edges [(2, 624), (3, 336), (5, 28), (43, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound645, SeedThirteen.chiefBound430, SeedThirteen.chiefBound258, SeedThirteen.chiefBound30, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1328 : ChiefCostBound 1328 2397875 :=
  chiefCostBound_edges [(2, 3147), (4, 101), (8, 3), (16, 1), (83, 2897)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 83] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound664, SeedThirteen.chiefBound332, SeedThirteen.chiefBound166, SeedThirteen.chiefBound83, SeedThirteen.chiefBound16, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1332 : ChiefCostBound 1332 62451 :=
  chiefCostBound_edges [(2, 907), (4, 85), (3, 972), (9, 55), (37, 348)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound666, SeedFourteen.chiefBound333, SeedFourteen.chiefBound444, SeedThirteen.chiefBound148, SeedThirteen.chiefBound36, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1339 : ChiefCostBound 1339 116 :=
  chiefCostBound_edges [(13, 1), (103, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [13, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound103, SeedThirteen.chiefBound13, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1353 : ChiefCostBound 1353 676 :=
  chiefCostBound_edges [(3, 52), (11, 4), (41, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound451, SeedThirteen.chiefBound123, SeedThirteen.chiefBound33, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1420 : ChiefCostBound 1420 53780 :=
  chiefCostBound_edges [(2, 532), (4, 76), (5, 89), (71, 23)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound710, ordinaryChiefBound355, SeedThirteen.chiefBound284, SeedThirteen.chiefBound20, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1443 : ChiefCostBound 1443 650 :=
  chiefCostBound_edges [(3, 50), (13, 4), (37, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound481, SeedThirteen.chiefBound111, SeedThirteen.chiefBound39, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1460 : ChiefCostBound 1460 56594 :=
  chiefCostBound_edges [(2, 546), (4, 78), (5, 91), (73, 23)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound730, ordinaryChiefBound365, chiefBound292, SeedThirteen.chiefBound20, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1536 : ChiefCostBound 1536 20849971436190583168354399523057858515971 :=
  chiefCostBound_edges [(2, 110217270794283457135290419715), (4, 148569113751820584195), (8, 25484056416899), (16, 277055811), (32, 95075), (64, 507), (128, 21), (256, 3), (512, 1), (3, 17900250981552788648560562897971839489)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound768, SeedThirteen.chiefBound384, SeedThirteen.chiefBound192, SeedThirteen.chiefBound96, SeedThirteen.chiefBound48, SeedThirteen.chiefBound24, SeedThirteen.chiefBound12, SeedThirteen.chiefBound6, SeedThirteen.chiefBound3, ordinaryChiefBound512, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1606 : ChiefCostBound 1606 588 :=
  chiefCostBound_edges [(2, 84), (11, 3), (73, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 11, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound803, SeedFourteen.chiefBound146, SeedThirteen.chiefBound22, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1624 : ChiefCostBound 1624 880732 :=
  chiefCostBound_edges [(2, 13964), (4, 252), (8, 36), (7, 1365), (29, 639)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 7, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound812, SeedThirteen.chiefBound406, SeedThirteen.chiefBound203, SeedThirteen.chiefBound232, SeedThirteen.chiefBound56, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1804 : ChiefCostBound 1804 35132 :=
  chiefCostBound_edges [(2, 364), (4, 52), (11, 59), (41, 29)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound902, ordinaryChiefBound451, SeedThirteen.chiefBound164, SeedThirteen.chiefBound44, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1888 : ChiefCostBound 1888 6087671419 :=
  chiefCostBound_edges [(2, 1362971), (4, 2355), (8, 77), (16, 3), (32, 1), (59, 4054049)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 59] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound944, SeedThirteen.chiefBound472, SeedThirteen.chiefBound236, SeedThirteen.chiefBound118, SeedThirteen.chiefBound59, SeedThirteen.chiefBound32, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1896 : ChiefCostBound 1896 103476 :=
  chiefCostBound_edges [(2, 1644), (4, 28), (8, 4), (3, 3015), (79, 507)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound948, ordinaryChiefBound474, ordinaryChiefBound237, SeedThirteen.chiefBound632, SeedThirteen.chiefBound24, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1924 : ChiefCostBound 1924 34502 :=
  chiefCostBound_edges [(2, 350), (4, 50), (13, 55), (37, 31)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound962, ordinaryChiefBound481, SeedThirteen.chiefBound148, SeedThirteen.chiefBound52, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound1972 : ChiefCostBound 1972 31154 :=
  chiefCostBound_edges [(2, 322), (4, 46), (17, 47), (29, 35)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 17, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound986, SeedFourteen.chiefBound493, SeedThirteen.chiefBound116, SeedThirteen.chiefBound68, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2068 : ChiefCostBound 2068 44294 :=
  chiefCostBound_edges [(2, 406), (4, 58), (11, 65), (47, 29)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 11, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1034, SeedFourteen.chiefBound517, SeedThirteen.chiefBound188, SeedThirteen.chiefBound44, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2130 : ChiefCostBound 2130 14820 :=
  chiefCostBound_edges [(2, 988), (3, 532), (5, 28), (71, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1065, ordinaryChiefBound710, SeedThirteen.chiefBound426, SeedThirteen.chiefBound30, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2136 : ChiefCostBound 2136 114236 :=
  chiefCostBound_edges [(2, 1804), (4, 28), (8, 4), (3, 3345), (89, 507)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 89] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1068, SeedThirteen.chiefBound534, SeedThirteen.chiefBound267, ordinaryChiefBound712, SeedThirteen.chiefBound24, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2255 : ChiefCostBound 2255 33762 :=
  chiefCostBound_edges [(5, 52), (11, 46), (41, 16)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound451, SeedFourteen.chiefBound205, SeedThirteen.chiefBound55, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2272 : ChiefCostBound 2272 8430760711 :=
  chiefCostBound_edges [(2, 1843559), (4, 2751), (8, 89), (16, 3), (32, 1), (71, 4054049)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1136, SeedThirteen.chiefBound568, SeedThirteen.chiefBound284, SeedThirteen.chiefBound142, SeedThirteen.chiefBound71, SeedThirteen.chiefBound32, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2368 : ChiefCostBound 2368 521449638947877 :=
  chiefCostBound_edges [(2, 2798468645), (4, 673381), (8, 1629), (16, 55), (32, 3), (64, 1), (37, 181515927617)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1184, SeedThirteen.chiefBound592, SeedThirteen.chiefBound296, SeedThirteen.chiefBound148, SeedThirteen.chiefBound74, SeedThirteen.chiefBound37, SeedThirteen.chiefBound64, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2370 : ChiefCostBound 2370 16380 :=
  chiefCostBound_edges [(2, 1092), (3, 588), (5, 28), (79, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1185, SeedThirteen.chiefBound790, ordinaryChiefBound474, SeedThirteen.chiefBound30, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
