module

public import Erdos1160.FifteenOrdinaryChiefBounds17

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound29640 : ChiefCostBound 29640 1054274301072 :=
  chiefCostBound_edges [(2, 4160785392), (4, 14078960), (8, 454160), (3, 3890761758), (5, 76505184), (13, 36668760), (19, 21635502)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound14820, ordinaryChiefBound7410, ordinaryChiefBound3705, SeedFourteen.chiefBound9880, SeedThirteen.chiefBound5928, SeedThirteen.chiefBound2280, SeedThirteen.chiefBound1560, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29700 : ChiefCostBound 29700 1143116829257434 :=
  chiefCostBound_edges [(2, 2731728660882), (4, 29426670798), (3, 338897409736), (9, 759172052), (27, 5000105), (5, 26197471994), (25, 10924064), (11, 30343931459)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 5, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14850, SeedThirteen.chiefBound7425, SeedFourteen.chiefBound9900, SeedThirteen.chiefBound3300, SeedThirteen.chiefBound1100, SeedThirteen.chiefBound5940, SeedThirteen.chiefBound1188, SeedThirteen.chiefBound2700, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29760 : ChiefCostBound 29760 2040757534890665589268 :=
  chiefCostBound_edges [(2, 2482919234074132), (4, 151681144084), (8, 79213812), (16, 635612), (32, 7020), (64, 468), (3, 3089931244993597772), (5, 95323941872293492), (31, 11323105101106364)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 5, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14880, SeedFourteen.chiefBound7440, SeedFourteen.chiefBound3720, SeedFourteen.chiefBound1860, SeedFourteen.chiefBound930, SeedFourteen.chiefBound465, SeedFourteen.chiefBound9920, SeedThirteen.chiefBound5952, SeedThirteen.chiefBound960, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29808 : ChiefCostBound 29808 238531928169253118 :=
  chiefCostBound_edges [(2, 58550234276014), (4, 178064379314), (8, 971503550), (16, 26786642), (3, 6701330117408), (9, 4809865769), (27, 26390740), (81, 363575), (23, 46337611367390)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 3, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14904, SeedThirteen.chiefBound7452, SeedThirteen.chiefBound3726, SeedThirteen.chiefBound1863, SeedFourteen.chiefBound9936, SeedThirteen.chiefBound3312, SeedThirteen.chiefBound1104, SeedThirteen.chiefBound368, SeedThirteen.chiefBound1296, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29952 : ChiefCostBound 29952 1332819106245636056791997819109874657 :=
  chiefCostBound_edges [(2, 397694099006585859818052577), (4, 15471335560062319585), (8, 36078450960353), (16, 2824473889), (32, 3025977), (64, 29811), (128, 739), (256, 61), (3, 554897016210684135672893103823516), (9, 483125559489168077007765973005), (13, 125338337657603901119730636808740)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14976, SeedThirteen.chiefBound7488, SeedThirteen.chiefBound3744, SeedThirteen.chiefBound1872, SeedThirteen.chiefBound936, SeedThirteen.chiefBound468, SeedThirteen.chiefBound234, SeedThirteen.chiefBound117, SeedFourteen.chiefBound9984, SeedFourteen.chiefBound3328, chiefBound2304, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29988 : ChiefCostBound 29988 3150353048764 :=
  chiefCostBound_edges [(2, 7653197900), (4, 163012244), (3, 5919954770), (9, 41860329), (7, 53049274), (49, 34211), (17, 63244456)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 7, 7, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14994, SeedFourteen.chiefBound7497, ordinaryChiefBound9996, SeedThirteen.chiefBound3332, SeedThirteen.chiefBound4284, SeedThirteen.chiefBound612, SeedThirteen.chiefBound1764, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30000 : ChiefCostBound 30000 474062062358394781215232 :=
  chiefCostBound_edges [(2, 110792289380450113472), (4, 240535253512562880), (8, 1171061150512528), (16, 18717462117504), (3, 280811951927452969964), (5, 3701183400023482), (25, 17719409507), (125, 9666652), (625, 95075)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 5, 5, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15000, SeedThirteen.chiefBound7500, SeedThirteen.chiefBound3750, SeedThirteen.chiefBound1875, SeedFourteen.chiefBound10000, SeedThirteen.chiefBound6000, SeedThirteen.chiefBound1200, SeedThirteen.chiefBound240, SeedThirteen.chiefBound48, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30192 : ChiefCostBound 30192 1253800529986 :=
  chiefCostBound_edges [(2, 267067410), (4, 2091278), (8, 10530), (16, 702), (3, 7945027054), (17, 46738396), (37, 19636396)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 17, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15096, SeedFourteen.chiefBound7548, SeedFourteen.chiefBound3774, SeedFourteen.chiefBound1887, ordinaryChiefBound10064, SeedFourteen.chiefBound1776, SeedThirteen.chiefBound816, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30240 : ChiefCostBound 30240 1044484499899145666774 :=
  chiefCostBound_edges [(2, 21499657738720790), (4, 6228947120646), (8, 16003902466), (16, 106002090), (32, 2211126), (3, 129682273680465062), (9, 131787905059324), (27, 304402797156), (5, 71623036907233952), (7, 64895040140928624)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 3, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15120, SeedThirteen.chiefBound7560, SeedThirteen.chiefBound3780, SeedThirteen.chiefBound1890, SeedThirteen.chiefBound945, SeedFourteen.chiefBound10080, SeedThirteen.chiefBound3360, SeedThirteen.chiefBound1120, SeedThirteen.chiefBound6048, SeedThirteen.chiefBound4320, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30360 : ChiefCostBound 30360 1229715169584 :=
  chiefCostBound_edges [(2, 4835061120), (4, 15750480), (8, 508080), (3, 4534340238), (5, 85019430), (11, 49001772), (23, 17548752)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound15180, ordinaryChiefBound7590, ordinaryChiefBound3795, ordinaryChiefBound10120, SeedThirteen.chiefBound6072, SeedThirteen.chiefBound2760, SeedThirteen.chiefBound1320, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30400 : ChiefCostBound 30400 57401016277077089270439 :=
  chiefCostBound_edges [(2, 71316830352342567), (4, 4327849894055), (8, 2226699919), (16, 17615953), (32, 180683), (64, 12069), (5, 671433973641895784), (25, 140474820681363), (19, 100450046338140810)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 5, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15200, SeedThirteen.chiefBound7600, SeedThirteen.chiefBound3800, SeedThirteen.chiefBound1900, SeedThirteen.chiefBound950, SeedThirteen.chiefBound475, SeedThirteen.chiefBound6080, SeedThirteen.chiefBound1216, SeedThirteen.chiefBound1600, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30420 : ChiefCostBound 30420 6517178513056 :=
  chiefCostBound_edges [(2, 15120589808), (4, 323962736), (3, 12018227366), (9, 85458591), (5, 448443322), (13, 28330006), (169, 22259)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 13, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15210, SeedThirteen.chiefBound7605, SeedFourteen.chiefBound10140, SeedThirteen.chiefBound3380, SeedThirteen.chiefBound6084, SeedThirteen.chiefBound2340, SeedThirteen.chiefBound180, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30576 : ChiefCostBound 30576 2920893368882946 :=
  chiefCostBound_edges [(2, 808406825154), (4, 3298477430), (8, 18786930), (16, 606446), (3, 5917150983447), (7, 34163926596), (49, 15788860), (13, 49162977043)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 7, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15288, SeedThirteen.chiefBound7644, SeedThirteen.chiefBound3822, SeedThirteen.chiefBound1911, SeedFourteen.chiefBound10192, SeedThirteen.chiefBound4368, SeedThirteen.chiefBound624, SeedThirteen.chiefBound2352, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30600 : ChiefCostBound 30600 395475302239104 :=
  chiefCostBound_edges [(2, 972932605552), (4, 3208012800), (8, 66122208), (3, 486388412766), (9, 1681909153), (5, 8565901434), (25, 3459121), (17, 5422834110)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 5, 5, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15300, SeedThirteen.chiefBound7650, SeedThirteen.chiefBound3825, SeedFourteen.chiefBound10200, SeedFourteen.chiefBound3400, SeedThirteen.chiefBound6120, SeedThirteen.chiefBound1224, SeedThirteen.chiefBound1800, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30624 : ChiefCostBound 30624 5513871394303720 :=
  chiefCostBound_edges [(2, 329985590632), (4, 120652392), (8, 960536), (16, 7800), (32, 520), (3, 17329675460376), (11, 265123831452), (29, 92702172804)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 11, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15312, SeedThirteen.chiefBound7656, SeedThirteen.chiefBound3828, SeedThirteen.chiefBound1914, SeedThirteen.chiefBound957, SeedFourteen.chiefBound10208, SeedFourteen.chiefBound2784, SeedThirteen.chiefBound1056, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30672 : ChiefCostBound 30672 48920727888032 :=
  chiefCostBound_edges [(2, 9687981472), (4, 59778944), (8, 270416), (16, 14624), (3, 31687165385), (9, 122892820), (27, 1843559), (71, 3461620856)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15336, SeedFourteen.chiefBound7668, SeedFourteen.chiefBound3834, SeedFourteen.chiefBound1917, SeedFourteen.chiefBound10224, SeedFourteen.chiefBound3408, SeedFourteen.chiefBound1136, SeedThirteen.chiefBound432, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30780 : ChiefCostBound 30780 1833174161556070 :=
  chiefCostBound_edges [(2, 4306363563402), (4, 58401169302), (3, 58905948586), (9, 50316346), (27, 305384), (81, 5888), (5, 151816358430), (19, 88491406544)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound15390, ordinaryChiefBound7695, SeedFourteen.chiefBound10260, SeedThirteen.chiefBound3420, SeedThirteen.chiefBound1140, SeedThirteen.chiefBound380, SeedThirteen.chiefBound6156, SeedThirteen.chiefBound1620, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30800 : ChiefCostBound 30800 45578096247832530 :=
  chiefCostBound_edges [(2, 11244606070722), (4, 44835380342), (8, 218161590), (16, 7046186), (5, 596870793470), (25, 131072746), (7, 822016156831), (11, 270064312619)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5, 5, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15400, SeedThirteen.chiefBound7700, SeedThirteen.chiefBound3850, SeedThirteen.chiefBound1925, SeedThirteen.chiefBound6160, SeedThirteen.chiefBound1232, SeedThirteen.chiefBound4400, SeedThirteen.chiefBound2800, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30888 : ChiefCostBound 30888 23486892411918 :=
  chiefCostBound_edges [(2, 64241629738), (4, 259588602), (8, 5960550), (3, 11183782254), (9, 40234200), (27, 403768), (11, 2241633840), (13, 2095266112)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15444, SeedThirteen.chiefBound7722, SeedThirteen.chiefBound3861, SeedFourteen.chiefBound10296, SeedThirteen.chiefBound3432, SeedThirteen.chiefBound1144, SeedThirteen.chiefBound2808, SeedThirteen.chiefBound2376, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30912 : ChiefCostBound 30912 1307570198850790128850 :=
  chiefCostBound_edges [(2, 1690178544834130), (4, 106300140946), (8, 59741538), (16, 486734), (32, 5850), (64, 390), (3, 2059067561779488734), (7, 54490522295282708), (23, 13633463438858068)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 7, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15456, SeedThirteen.chiefBound7728, SeedThirteen.chiefBound3864, SeedThirteen.chiefBound1932, SeedThirteen.chiefBound966, SeedThirteen.chiefBound483, ordinaryChiefBound10304, SeedThirteen.chiefBound4416, SeedThirteen.chiefBound1344, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound30996 : ChiefCostBound 30996 354056497210 :=
  chiefCostBound_edges [(2, 739348650), (4, 19042998), (3, 287730538), (9, 1206320), (27, 24824), (7, 29224304), (41, 9409920)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 7, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15498, SeedFourteen.chiefBound7749, SeedFourteen.chiefBound10332, SeedThirteen.chiefBound3444, SeedThirteen.chiefBound1148, ordinaryChiefBound4428, SeedThirteen.chiefBound756, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31000 : ChiefCostBound 31000 9284869230577718 :=
  chiefCostBound_edges [(2, 35174169448010), (4, 86056437342), (8, 2779095906), (5, 8153359243), (25, 796828), (125, 1431), (31, 6079205408)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 5, 5, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15500, SeedThirteen.chiefBound7750, SeedThirteen.chiefBound3875, ordinaryChiefBound6200, SeedThirteen.chiefBound1240, SeedThirteen.chiefBound248, SeedThirteen.chiefBound1000, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31020 : ChiefCostBound 31020 30968559168 :=
  chiefCostBound_edges [(2, 53426640), (4, 1723440), (3, 228985002), (5, 2081090), (11, 1265420), (47, 152912)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 11, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15510, SeedFourteen.chiefBound7755, ordinaryChiefBound10340, ordinaryChiefBound6204, SeedFourteen.chiefBound2820, SeedThirteen.chiefBound660, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31200 : ChiefCostBound 31200 21271453396052904826 :=
  chiefCostBound_edges [(2, 715612058052058), (4, 259498549562), (8, 1078941774), (16, 8036410), (32, 259494), (3, 20554021989967221), (5, 354059004385726), (25, 106557486044), (13, 225559200909027)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 5, 5, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15600, SeedThirteen.chiefBound7800, SeedThirteen.chiefBound3900, SeedThirteen.chiefBound1950, SeedThirteen.chiefBound975, SeedFourteen.chiefBound10400, SeedThirteen.chiefBound6240, SeedThirteen.chiefBound1248, SeedThirteen.chiefBound2400, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
