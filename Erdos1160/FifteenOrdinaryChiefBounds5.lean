module

public import Erdos1160.FifteenOrdinaryChiefBounds4

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound6408 : ChiefCostBound 6408 16076545 :=
  chiefCostBound_edges [(2, 184547), (4, 1271), (8, 137), (3, 114236), (9, 3345), (89, 16980)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 89] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3204, SeedThirteen.chiefBound1602, SeedThirteen.chiefBound801, ordinaryChiefBound2136, ordinaryChiefBound712, SeedThirteen.chiefBound72, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6424 : ChiefCostBound 6424 6329548 :=
  chiefCostBound_edges [(2, 96476), (4, 588), (8, 84), (11, 2817), (73, 771)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 11, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound3212, ordinaryChiefBound1606, ordinaryChiefBound803, ordinaryChiefBound584, SeedThirteen.chiefBound88, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6510 : ChiefCostBound 6510 17665040 :=
  chiefCostBound_edges [(2, 569840), (3, 213690), (5, 7410), (7, 7020), (31, 2340)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5, 7, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3255, SeedFourteen.chiefBound2170, SeedThirteen.chiefBound1302, SeedFourteen.chiefBound930, SeedThirteen.chiefBound210, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6561 : ChiefCostBound 6561 64878470759165072372774275094001386574058 :=
  chiefCostBound_edges [(3, 2244083411269416426849573346), (9, 169758523325571382), (27, 9361038214), (81, 125470), (243, 136), (729, 4), (2187, 1), (6561, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 3, 3, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2187, SeedThirteen.chiefBound729, SeedThirteen.chiefBound243, SeedThirteen.chiefBound81, SeedThirteen.chiefBound27, SeedThirteen.chiefBound9, SeedThirteen.chiefBound3, SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6656 : ChiefCostBound 6656 107446079707399499988824882259016311656461 :=
  chiefCostBound_edges [(2, 483125559489168077007765973005), (4, 542771709651947246605), (8, 78870369491469), (16, 695719181), (32, 203725), (64, 837), (128, 31), (256, 3), (512, 1), (13, 17900250981552788648560562897971839489)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3328, SeedFourteen.chiefBound1664, SeedThirteen.chiefBound832, SeedThirteen.chiefBound416, SeedThirteen.chiefBound208, SeedThirteen.chiefBound104, SeedThirteen.chiefBound52, SeedThirteen.chiefBound26, SeedThirteen.chiefBound13, ordinaryChiefBound512, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6696 : ChiefCostBound 6696 3890152032 :=
  chiefCostBound_edges [(2, 21762624), (4, 189136), (8, 9184), (3, 5197137), (9, 51828), (27, 1431), (31, 4499688)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound3348, SeedFourteen.chiefBound1674, SeedFourteen.chiefBound837, SeedFourteen.chiefBound2232, SeedThirteen.chiefBound744, SeedThirteen.chiefBound248, SeedThirteen.chiefBound216, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6765 : ChiefCostBound 6765 1350480 :=
  chiefCostBound_edges [(3, 33762), (5, 676), (11, 598), (41, 208)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound2255, ordinaryChiefBound1353, SeedFourteen.chiefBound615, SeedThirteen.chiefBound165, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6816 : ChiefCostBound 6816 1085024630484 :=
  chiefCostBound_edges [(2, 122892820), (4, 94868), (8, 1516), (16, 28), (32, 4), (3, 8430760711), (71, 277055811)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3408, SeedThirteen.chiefBound1704, SeedThirteen.chiefBound852, SeedThirteen.chiefBound426, SeedThirteen.chiefBound213, ordinaryChiefBound2272, SeedThirteen.chiefBound96, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6916 : ChiefCostBound 6916 41317482 :=
  chiefCostBound_edges [(2, 197730), (4, 13182), (7, 12776), (13, 7334), (19, 4412)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 7, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3458, SeedFourteen.chiefBound1729, SeedThirteen.chiefBound988, SeedThirteen.chiefBound532, SeedThirteen.chiefBound364, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6966 : ChiefCostBound 6966 1339104370 :=
  chiefCostBound_edges [(2, 43735102), (3, 213520), (9, 949), (27, 28), (81, 3), (43, 2767854)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 3, 3, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound3483, SeedFourteen.chiefBound2322, SeedFourteen.chiefBound774, SeedThirteen.chiefBound258, SeedThirteen.chiefBound86, SeedThirteen.chiefBound162, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7084 : ChiefCostBound 7084 48356810 :=
  chiefCostBound_edges [(2, 222270), (4, 14818), (7, 14126), (11, 9722), (23, 3614)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 7, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3542, SeedThirteen.chiefBound1771, SeedThirteen.chiefBound1012, SeedThirteen.chiefBound644, SeedThirteen.chiefBound308, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7095 : ChiefCostBound 7095 1469680 :=
  chiefCostBound_edges [(3, 36742), (5, 702), (11, 624), (43, 208)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 11, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2365, SeedThirteen.chiefBound1419, SeedFourteen.chiefBound645, SeedThirteen.chiefBound165, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7125 : ChiefCostBound 7125 87696781872 :=
  chiefCostBound_edges [(3, 726825894), (5, 481572), (25, 312), (125, 4), (19, 3167254)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 5, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2375, SeedThirteen.chiefBound1425, SeedThirteen.chiefBound285, SeedThirteen.chiefBound57, SeedThirteen.chiefBound375, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7215 : ChiefCostBound 7215 1319600 :=
  chiefCostBound_edges [(3, 32990), (5, 650), (13, 546), (37, 234)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound2405, ordinaryChiefBound1443, SeedThirteen.chiefBound555, SeedThirteen.chiefBound195, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7254 : ChiefCostBound 7254 1003950 :=
  chiefCostBound_edges [(2, 48626), (3, 8580), (9, 308), (13, 865), (31, 739)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 13, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound3627, SeedFourteen.chiefBound2418, SeedFourteen.chiefBound806, SeedThirteen.chiefBound558, SeedThirteen.chiefBound234, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7308 : ChiefCostBound 7308 138148882 :=
  chiefCostBound_edges [(2, 708750), (4, 32274), (3, 689948), (9, 13964), (7, 49907), (29, 23991)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 7, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3654, SeedFourteen.chiefBound1827, SeedFourteen.chiefBound2436, SeedFourteen.chiefBound812, SeedThirteen.chiefBound1044, SeedThirteen.chiefBound252, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7360 : ChiefCostBound 7360 1190947355349039636 :=
  chiefCostBound_edges [(2, 3312816483156), (4, 405075700), (8, 483940), (16, 7844), (32, 196), (64, 28), (5, 197302371705239), (23, 32194614481925)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 5, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3680, SeedThirteen.chiefBound1840, SeedThirteen.chiefBound920, SeedThirteen.chiefBound460, SeedThirteen.chiefBound230, SeedThirteen.chiefBound115, SeedThirteen.chiefBound1472, SeedThirteen.chiefBound320, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7400 : ChiefCostBound 7400 13283322373 :=
  chiefCostBound_edges [(2, 100841383), (4, 592559), (8, 39537), (5, 1083658), (25, 1629), (37, 177658)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 5, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3700, SeedThirteen.chiefBound1850, SeedThirteen.chiefBound925, chiefBound1480, SeedThirteen.chiefBound296, SeedThirteen.chiefBound200, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7410 : ChiefCostBound 7410 14078960 :=
  chiefCostBound_edges [(2, 454160), (3, 170310), (5, 6240), (13, 4680), (19, 3510)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound3705, SeedFourteen.chiefBound2470, SeedThirteen.chiefBound1482, SeedThirteen.chiefBound570, SeedThirteen.chiefBound390, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7436 : ChiefCostBound 7436 223263105 :=
  chiefCostBound_edges [(2, 1098915), (4, 73357), (11, 52070), (13, 6656), (169, 29)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 11, 13, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3718, SeedThirteen.chiefBound1859, SeedThirteen.chiefBound676, SeedThirteen.chiefBound572, SeedThirteen.chiefBound44, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7520 : ChiefCostBound 7520 21506854069116 :=
  chiefCostBound_edges [(2, 2377481884), (4, 1661068), (8, 25628), (16, 364), (32, 52), (5, 4132096495), (47, 339259909)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 5, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3760, SeedFourteen.chiefBound1880, SeedFourteen.chiefBound940, SeedFourteen.chiefBound470, SeedFourteen.chiefBound235, SeedThirteen.chiefBound1504, SeedThirteen.chiefBound160, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7590 : ChiefCostBound 7590 15750480 :=
  chiefCostBound_edges [(2, 508080), (3, 190530), (5, 6630), (11, 5460), (23, 3120)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound3795, ordinaryChiefBound2530, SeedThirteen.chiefBound1518, SeedThirteen.chiefBound690, SeedThirteen.chiefBound330, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7632 : ChiefCostBound 7632 17507940209 :=
  chiefCostBound_edges [(2, 8626057), (4, 92531), (8, 1019), (16, 101), (3, 77857180), (9, 1150325), (53, 6501956)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3816, SeedThirteen.chiefBound1908, SeedThirteen.chiefBound954, SeedThirteen.chiefBound477, ordinaryChiefBound2544, SeedFourteen.chiefBound848, SeedThirteen.chiefBound144, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7695 : ChiefCostBound 7695 58401169302 :=
  chiefCostBound_edges [(3, 5899782), (9, 17058), (27, 312), (81, 24), (5, 24026806), (19, 16020752)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 3, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2565, SeedThirteen.chiefBound855, SeedThirteen.chiefBound285, SeedThirteen.chiefBound95, SeedThirteen.chiefBound1539, SeedThirteen.chiefBound405, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
