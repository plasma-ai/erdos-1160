module

public import Erdos1160.FifteenOrdinaryChiefBounds1

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound2405 : ChiefCostBound 2405 32990 :=
  chiefCostBound_edges [(5, 50), (13, 42), (37, 18)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound481, SeedThirteen.chiefBound185, SeedThirteen.chiefBound65, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2460 : ChiefCostBound 2460 1003862 :=
  chiefCostBound_edges [(2, 8970), (4, 598), (3, 20210), (5, 1036), (41, 460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1230, SeedFourteen.chiefBound615, ordinaryChiefBound820, SeedThirteen.chiefBound492, SeedThirteen.chiefBound60, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2472 : ChiefCostBound 2472 129300 :=
  chiefCostBound_edges [(2, 2028), (4, 28), (8, 4), (3, 3807), (103, 507)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1236, ordinaryChiefBound618, ordinaryChiefBound309, ordinaryChiefBound824, SeedThirteen.chiefBound24, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2530 : ChiefCostBound 2530 190530 :=
  chiefCostBound_edges [(2, 12702), (5, 238), (11, 196), (23, 112)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1265, SeedThirteen.chiefBound506, SeedThirteen.chiefBound230, SeedThirteen.chiefBound110, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2544 : ChiefCostBound 2544 77857180 :=
  chiefCostBound_edges [(2, 75500), (4, 1228), (8, 28), (16, 4), (3, 1150325), (53, 95075)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1272, SeedThirteen.chiefBound636, SeedThirteen.chiefBound318, SeedThirteen.chiefBound159, SeedFourteen.chiefBound848, SeedThirteen.chiefBound48, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2560 : ChiefCostBound 2560 28053692106132940794245456922837023727621 :=
  chiefCostBound_edges [(2, 145767191352587395217155493893), (4, 192372668722667997189), (8, 32194614481925), (16, 339259909), (32, 112709), (64, 573), (128, 23), (256, 3), (512, 1), (5, 17900250981552788648560562897971839489)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1280, SeedThirteen.chiefBound640, SeedThirteen.chiefBound320, SeedThirteen.chiefBound160, SeedThirteen.chiefBound80, SeedThirteen.chiefBound40, SeedThirteen.chiefBound20, SeedThirteen.chiefBound10, SeedThirteen.chiefBound5, ordinaryChiefBound512, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2568 : ChiefCostBound 2568 133604 :=
  chiefCostBound_edges [(2, 2092), (4, 28), (8, 4), (3, 3939), (107, 507)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 107] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1284, SeedFourteen.chiefBound642, SeedFourteen.chiefBound321, ordinaryChiefBound856, SeedThirteen.chiefBound24, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2580 : ChiefCostBound 2580 1087664 :=
  chiefCostBound_edges [(2, 9360), (4, 624), (3, 21944), (5, 1068), (43, 460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1290, SeedFourteen.chiefBound645, SeedFourteen.chiefBound860, SeedThirteen.chiefBound516, SeedThirteen.chiefBound60, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2584 : ChiefCostBound 2584 1090492 :=
  chiefCostBound_edges [(2, 17324), (4, 252), (8, 36), (17, 1035), (19, 969)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 17, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1292, SeedThirteen.chiefBound646, SeedThirteen.chiefBound323, SeedThirteen.chiefBound152, SeedThirteen.chiefBound136, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2624 : ChiefCostBound 2624 656652325973801 :=
  chiefCostBound_edges [(2, 3299626921), (4, 780329), (8, 1761), (16, 59), (32, 3), (64, 1), (41, 181515927617)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1312, SeedFourteen.chiefBound656, SeedThirteen.chiefBound328, SeedThirteen.chiefBound164, SeedThirteen.chiefBound82, SeedThirteen.chiefBound41, SeedThirteen.chiefBound64, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2678 : ChiefCostBound 2678 812 :=
  chiefCostBound_edges [(2, 116), (13, 3), (103, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 13, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1339, ordinaryChiefBound206, SeedThirteen.chiefBound26, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2706 : ChiefCostBound 2706 10140 :=
  chiefCostBound_edges [(2, 676), (3, 364), (11, 28), (41, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1353, ordinaryChiefBound902, SeedThirteen.chiefBound246, SeedThirteen.chiefBound66, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2840 : ChiefCostBound 2840 3553588 :=
  chiefCostBound_edges [(2, 53780), (4, 532), (8, 76), (5, 2751), (71, 573)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1420, ordinaryChiefBound710, ordinaryChiefBound355, SeedThirteen.chiefBound568, SeedThirteen.chiefBound40, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2886 : ChiefCostBound 2886 9750 :=
  chiefCostBound_edges [(2, 650), (3, 350), (13, 28), (37, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1443, ordinaryChiefBound962, SeedThirteen.chiefBound222, SeedThirteen.chiefBound78, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound2920 : ChiefCostBound 2920 3743590 :=
  chiefCostBound_edges [(2, 56594), (4, 546), (8, 78), (5, 2817), (73, 573)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1460, ordinaryChiefBound730, ordinaryChiefBound365, ordinaryChiefBound584, SeedThirteen.chiefBound40, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3016 : ChiefCostBound 3016 1494154 :=
  chiefCostBound_edges [(2, 23486), (4, 294), (8, 42), (13, 1365), (29, 837)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 13, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1508, SeedThirteen.chiefBound754, SeedThirteen.chiefBound377, SeedThirteen.chiefBound232, SeedThirteen.chiefBound104, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3180 : ChiefCostBound 3180 1557434 :=
  chiefCostBound_edges [(2, 11310), (4, 754), (3, 31694), (5, 1228), (53, 460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1590, SeedFourteen.chiefBound795, SeedFourteen.chiefBound1060, SeedThirteen.chiefBound636, SeedThirteen.chiefBound60, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3195 : ChiefCostBound 3195 108370 :=
  chiefCostBound_edges [(3, 988), (9, 76), (5, 119), (71, 53)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1065, ordinaryChiefBound355, SeedThirteen.chiefBound639, SeedThirteen.chiefBound45, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3212 : ChiefCostBound 3212 96476 :=
  chiefCostBound_edges [(2, 588), (4, 84), (11, 91), (73, 29)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 11, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1606, ordinaryChiefBound803, chiefBound292, SeedThirteen.chiefBound44, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3348 : ChiefCostBound 3348 21762624 :=
  chiefCostBound_edges [(2, 189136), (4, 9184), (3, 52887), (9, 876), (27, 49), (31, 46728)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1674, SeedFourteen.chiefBound837, SeedThirteen.chiefBound1116, SeedThirteen.chiefBound372, SeedThirteen.chiefBound124, SeedThirteen.chiefBound108, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3392 : ChiefCostBound 3392 1200570550941749 :=
  chiefCostBound_edges [(2, 5061444661), (4, 1150325), (8, 2157), (16, 71), (32, 3), (64, 1), (53, 181515927617)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1696, SeedFourteen.chiefBound848, SeedFourteen.chiefBound424, SeedThirteen.chiefBound212, SeedThirteen.chiefBound106, SeedThirteen.chiefBound53, SeedThirteen.chiefBound64, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3483 : ChiefCostBound 3483 43735102 :=
  chiefCostBound_edges [(3, 10816), (9, 91), (27, 4), (81, 1), (43, 125470)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 3, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1161, SeedFourteen.chiefBound387, SeedThirteen.chiefBound129, SeedThirteen.chiefBound43, SeedThirteen.chiefBound81, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3552 : ChiefCostBound 3552 376222897148 :=
  chiefCostBound_edges [(2, 46738396), (4, 58284), (8, 972), (16, 28), (32, 4), (3, 2798468645), (37, 277055811)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1776, SeedFourteen.chiefBound888, SeedFourteen.chiefBound444, SeedThirteen.chiefBound222, SeedThirteen.chiefBound111, SeedFourteen.chiefBound1184, SeedThirteen.chiefBound96, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3560 : ChiefCostBound 3560 5442454 :=
  chiefCostBound_edges [(2, 81698), (4, 658), (8, 94), (5, 3345), (89, 573)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 89] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1780, SeedThirteen.chiefBound890, SeedThirteen.chiefBound445, ordinaryChiefBound712, SeedThirteen.chiefBound40, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
