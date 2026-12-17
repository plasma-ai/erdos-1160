module

public import Erdos1160.FifteenOrdinaryChiefBounds2

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound3584 : ChiefCostBound 3584 38867459076745525165513929222759043574791 :=
  chiefCostBound_edges [(2, 196365312751466758161237612039), (4, 251043000411257457415), (8, 40682366391687), (16, 412228295), (32, 132391), (64, 639), (128, 25), (256, 3), (512, 1), (7, 17900250981552788648560562897971839489)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1792, SeedThirteen.chiefBound896, SeedThirteen.chiefBound448, SeedThirteen.chiefBound224, SeedThirteen.chiefBound112, SeedThirteen.chiefBound56, SeedThirteen.chiefBound28, SeedThirteen.chiefBound14, SeedThirteen.chiefBound7, ordinaryChiefBound512, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3627 : ChiefCostBound 3627 48626 :=
  chiefCostBound_edges [(3, 572), (9, 44), (13, 79), (31, 61)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 13, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1209, SeedFourteen.chiefBound403, SeedThirteen.chiefBound279, SeedThirteen.chiefBound117, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3705 : ChiefCostBound 3705 454160 :=
  chiefCostBound_edges [(3, 11354), (5, 416), (13, 312), (19, 234)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1235, SeedThirteen.chiefBound741, SeedThirteen.chiefBound285, SeedThirteen.chiefBound195, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3712 : ChiefCostBound 3712 2636011652994933615645 :=
  chiefCostBound_edges [(2, 310303742191133), (4, 1925323549), (8, 484061), (16, 1365), (32, 47), (64, 3), (128, 1), (29, 520012328115503233)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1856, SeedFourteen.chiefBound928, SeedThirteen.chiefBound464, SeedThirteen.chiefBound232, SeedThirteen.chiefBound116, SeedThirteen.chiefBound58, SeedThirteen.chiefBound29, SeedThirteen.chiefBound128, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3792 : ChiefCostBound 3792 146316532 :=
  chiefCostBound_edges [(2, 103476), (4, 1644), (8, 28), (16, 4), (3, 2204911), (79, 95075)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1896, ordinaryChiefBound948, ordinaryChiefBound474, ordinaryChiefBound237, SeedThirteen.chiefBound1264, SeedThirteen.chiefBound48, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3795 : ChiefCostBound 3795 508080 :=
  chiefCostBound_edges [(3, 12702), (5, 442), (11, 364), (23, 208)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1265, SeedThirteen.chiefBound759, SeedThirteen.chiefBound345, SeedThirteen.chiefBound165, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3840 : ChiefCostBound 3840 206246260820402120990433666380348 :=
  chiefCostBound_edges [(2, 135877865356649307593020), (4, 11323105101106364), (8, 59090206332), (16, 9666652), (32, 23852), (64, 460), (128, 28), (256, 4), (3, 145767191352587395217155493893), (5, 110217270794283457135290419715)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1920, SeedThirteen.chiefBound960, SeedThirteen.chiefBound480, SeedThirteen.chiefBound240, SeedThirteen.chiefBound120, SeedThirteen.chiefBound60, SeedThirteen.chiefBound30, SeedThirteen.chiefBound15, chiefBound1280, SeedFourteen.chiefBound768, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound3984 : ChiefCostBound 3984 158814820 :=
  chiefCostBound_edges [(2, 107780), (4, 1708), (8, 28), (16, 4), (3, 2397875), (83, 95075)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 83] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound1992, SeedThirteen.chiefBound996, SeedThirteen.chiefBound498, SeedThirteen.chiefBound249, ordinaryChiefBound1328, SeedThirteen.chiefBound48, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4015 : ChiefCostBound 4015 96802 :=
  chiefCostBound_edges [(5, 84), (11, 78), (73, 16)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 11, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound803, ordinaryChiefBound365, SeedThirteen.chiefBound55, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4017 : ChiefCostBound 4017 1508 :=
  chiefCostBound_edges [(3, 116), (13, 4), (103, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 13, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound1339, ordinaryChiefBound309, SeedThirteen.chiefBound39, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4176 : ChiefCostBound 4176 6462006209 :=
  chiefCostBound_edges [(2, 4927705), (4, 49907), (8, 851), (16, 77), (3, 34324732), (9, 484061), (29, 6501956)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2088, SeedThirteen.chiefBound1044, SeedThirteen.chiefBound522, SeedThirteen.chiefBound261, SeedThirteen.chiefBound1392, SeedThirteen.chiefBound464, SeedThirteen.chiefBound144, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4248 : ChiefCostBound 4248 9709225 :=
  chiefCostBound_edges [(2, 105527), (4, 1061), (8, 107), (3, 81956), (9, 2355), (59, 16980)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 59] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2124, SeedFourteen.chiefBound1062, SeedFourteen.chiefBound531, SeedThirteen.chiefBound1416, SeedThirteen.chiefBound472, SeedThirteen.chiefBound72, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4260 : ChiefCostBound 4260 2616212 :=
  chiefCostBound_edges [(2, 14820), (4, 988), (3, 53780), (5, 1516), (71, 460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound2130, ordinaryChiefBound1065, ordinaryChiefBound1420, SeedThirteen.chiefBound852, SeedThirteen.chiefBound60, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4275 : ChiefCostBound 4275 83171448 :=
  chiefCostBound_edges [(3, 481572), (9, 12069), (5, 17058), (25, 67), (19, 13598)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 5, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound1425, SeedThirteen.chiefBound475, SeedThirteen.chiefBound855, SeedThirteen.chiefBound171, SeedThirteen.chiefBound225, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4428 : ChiefCostBound 4428 29224304 :=
  chiefCostBound_edges [(2, 209456), (4, 10544), (3, 69347), (9, 1036), (27, 59), (41, 46728)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2214, SeedFourteen.chiefBound1107, SeedFourteen.chiefBound1476, SeedThirteen.chiefBound492, SeedThirteen.chiefBound164, SeedThirteen.chiefBound108, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4440 : ChiefCostBound 4440 106725606 :=
  chiefCostBound_edges [(2, 846410), (4, 8190), (8, 546), (3, 1083658), (5, 58284), (37, 23852)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2220, SeedThirteen.chiefBound1110, SeedThirteen.chiefBound555, chiefBound1480, SeedFourteen.chiefBound888, SeedThirteen.chiefBound120, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4472 : ChiefCostBound 4472 2853400 :=
  chiefCostBound_edges [(2, 44192), (4, 392), (8, 56), (13, 1827), (43, 837)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 13, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2236, SeedThirteen.chiefBound1118, SeedThirteen.chiefBound559, SeedFourteen.chiefBound344, SeedThirteen.chiefBound104, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4510 : ChiefCostBound 4510 506430 :=
  chiefCostBound_edges [(2, 33762), (5, 364), (11, 322), (41, 112)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound2255, ordinaryChiefBound902, SeedFourteen.chiefBound410, SeedThirteen.chiefBound110, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4554 : ChiefCostBound 4554 669150 :=
  chiefCostBound_edges [(2, 30466), (3, 6630), (9, 238), (11, 809), (23, 725)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2277, SeedThirteen.chiefBound1518, SeedThirteen.chiefBound506, SeedThirteen.chiefBound414, SeedThirteen.chiefBound198, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4617 : ChiefCostBound 4617 5752612647730 :=
  chiefCostBound_edges [(3, 24026806), (9, 7552), (27, 67), (81, 4), (243, 1), (19, 9361038214)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 3, 3, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound1539, SeedThirteen.chiefBound513, SeedThirteen.chiefBound171, SeedThirteen.chiefBound57, SeedThirteen.chiefBound19, SeedThirteen.chiefBound243, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4740 : ChiefCostBound 4740 3174764 :=
  chiefCostBound_edges [(2, 16380), (4, 1092), (3, 65468), (5, 1644), (79, 460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound2370, ordinaryChiefBound1185, SeedThirteen.chiefBound1580, ordinaryChiefBound948, SeedThirteen.chiefBound60, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4788 : ChiefCostBound 4788 63539582 :=
  chiefCostBound_edges [(2, 453150), (4, 19394), (3, 371618), (9, 7334), (7, 36567), (19, 23991)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 7, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2394, SeedFourteen.chiefBound1197, SeedThirteen.chiefBound1596, SeedThirteen.chiefBound532, SeedThirteen.chiefBound684, SeedThirteen.chiefBound252, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4810 : ChiefCostBound 4810 494850 :=
  chiefCostBound_edges [(2, 32990), (5, 350), (13, 294), (37, 126)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound2405, ordinaryChiefBound962, SeedThirteen.chiefBound370, SeedThirteen.chiefBound130, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound4872 : ChiefCostBound 4872 85995060 :=
  chiefCostBound_edges [(2, 689948), (4, 7020), (8, 468), (3, 880732), (7, 49676), (29, 26004)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 7, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2436, SeedThirteen.chiefBound1218, SeedThirteen.chiefBound609, ordinaryChiefBound1624, SeedThirteen.chiefBound696, SeedThirteen.chiefBound168, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
