module

public import Erdos1160.FifteenOrdinaryChiefBounds10

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound19200 : ChiefCostBound 19200 6976132270817411135185278912394753123 :=
  chiefCostBound_edges [(2, 2235918900605425351652256355), (4, 90475078616726242659), (8, 225559200909027), (16, 17719409507), (32, 20199147), (64, 186005), (128, 4903), (256, 329), (3, 1976231098608297123700469548638858), (5, 206246260820402120990433666380348), (25, 110217270794283457135290419715)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9600, SeedThirteen.chiefBound4800, SeedThirteen.chiefBound2400, SeedThirteen.chiefBound1200, SeedThirteen.chiefBound600, SeedThirteen.chiefBound300, SeedThirteen.chiefBound150, SeedThirteen.chiefBound75, chiefBound6400, ordinaryChiefBound3840, SeedFourteen.chiefBound768, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19320 : ChiefCostBound 19320 616105855856 :=
  chiefCostBound_edges [(2, 2443709920), (4, 10502800), (8, 338800), (3, 2212226238), (5, 59741538), (7, 49001772), (23, 10761756)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 7, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9660, SeedThirteen.chiefBound4830, SeedThirteen.chiefBound2415, SeedThirteen.chiefBound6440, SeedThirteen.chiefBound3864, SeedThirteen.chiefBound2760, SeedThirteen.chiefBound840, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19344 : ChiefCostBound 19344 505781926236 :=
  chiefCostBound_edges [(2, 155496060), (4, 1230452), (8, 8580), (16, 572), (3, 3098807460), (13, 37231540), (31, 15788860)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 13, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9672, SeedFourteen.chiefBound4836, SeedFourteen.chiefBound2418, SeedFourteen.chiefBound1209, SeedFourteen.chiefBound6448, SeedThirteen.chiefBound1488, SeedThirteen.chiefBound624, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19404 : ChiefCostBound 19404 1111716466060 :=
  chiefCostBound_edges [(2, 3758741108), (4, 75929516), (3, 2365770572), (9, 16291431), (7, 28900078), (49, 27767), (11, 63244456)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 7, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9702, SeedThirteen.chiefBound4851, SeedThirteen.chiefBound6468, SeedThirteen.chiefBound2156, SeedThirteen.chiefBound2772, SeedThirteen.chiefBound396, SeedThirteen.chiefBound1764, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19440 : ChiefCostBound 19440 314454234467004107080442 :=
  chiefCostBound_edges [(2, 50917843754436234922), (4, 70944560633320838), (8, 292472159063642), (16, 3626001753350), (3, 103900832083418576), (9, 2709145492592), (27, 1809848465), (81, 9666652), (243, 112709), (5, 48315194119631547410)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9720, SeedThirteen.chiefBound4860, SeedThirteen.chiefBound2430, SeedThirteen.chiefBound1215, SeedThirteen.chiefBound6480, SeedThirteen.chiefBound2160, SeedThirteen.chiefBound720, SeedThirteen.chiefBound240, SeedThirteen.chiefBound80, SeedThirteen.chiefBound3888, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19584 : ChiefCostBound 19584 568257352753282685800660697 :=
  chiefCostBound_edges [(2, 21235978822849540825), (4, 45791605852377), (8, 3513210137), (16, 3459121), (32, 34211), (64, 767), (128, 65), (3, 480135418511677171128268), (9, 860205998159977404945), (17, 83976502993108997255460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 3, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9792, SeedThirteen.chiefBound4896, SeedThirteen.chiefBound2448, SeedThirteen.chiefBound1224, SeedThirteen.chiefBound612, SeedThirteen.chiefBound306, SeedThirteen.chiefBound153, SeedFourteen.chiefBound6528, SeedFourteen.chiefBound2176, SeedFourteen.chiefBound1152, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19600 : ChiefCostBound 19600 34349179597746548 :=
  chiefCostBound_edges [(2, 11343438605572), (4, 46643196100), (8, 307932508), (16, 9989300), (5, 698794402543), (25, 234153010), (7, 270064312619), (49, 77807114)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5, 5, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9800, SeedThirteen.chiefBound4900, SeedThirteen.chiefBound2450, SeedThirteen.chiefBound1225, SeedThirteen.chiefBound3920, SeedThirteen.chiefBound784, SeedThirteen.chiefBound2800, SeedThirteen.chiefBound400, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19656 : ChiefCostBound 19656 15459363341046 :=
  chiefCostBound_edges [(2, 41164567538), (4, 201259434), (8, 4480310), (3, 7308121302), (9, 27015588), (27, 261868), (7, 2241633840), (13, 1824611232)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9828, SeedThirteen.chiefBound4914, SeedThirteen.chiefBound2457, SeedThirteen.chiefBound6552, SeedThirteen.chiefBound2184, SeedThirteen.chiefBound728, SeedThirteen.chiefBound2808, SeedThirteen.chiefBound1512, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19712 : ChiefCostBound 19712 8150655169799405602505255695062378 :=
  chiefCostBound_edges [(2, 3938669171126715526892906), (4, 264254027259783530), (8, 968728375146), (16, 131072746), (32, 211546), (64, 3614), (128, 126), (256, 18), (7, 360112601555264013369357705739), (11, 196365312751466758161237612039)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9856, SeedThirteen.chiefBound4928, SeedThirteen.chiefBound2464, SeedThirteen.chiefBound1232, SeedThirteen.chiefBound616, SeedThirteen.chiefBound308, SeedThirteen.chiefBound154, SeedThirteen.chiefBound77, SeedFourteen.chiefBound2816, chiefBound1792, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19760 : ChiefCostBound 19760 14226362433390 :=
  chiefCostBound_edges [(2, 3890761758), (4, 30131378), (8, 170310), (16, 11354), (5, 991355904), (13, 264559240), (19, 122758930)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9880, SeedFourteen.chiefBound4940, SeedFourteen.chiefBound2470, SeedFourteen.chiefBound1235, SeedFourteen.chiefBound3952, SeedThirteen.chiefBound1520, SeedThirteen.chiefBound1040, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19800 : ChiefCostBound 19800 140595704772840 :=
  chiefCostBound_edges [(2, 338897409736), (4, 1486834440), (8, 29143320), (3, 180186948732), (9, 603397063), (5, 4694837310), (25, 2819977), (11, 5422834110)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 5, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9900, SeedThirteen.chiefBound4950, SeedThirteen.chiefBound2475, SeedThirteen.chiefBound6600, SeedThirteen.chiefBound2200, SeedThirteen.chiefBound3960, SeedThirteen.chiefBound792, SeedThirteen.chiefBound1800, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19840 : ChiefCostBound 19840 56421377249151651919613132 :=
  chiefCostBound_edges [(2, 3089931244993597772), (4, 7059068828556), (8, 823452076), (16, 796828), (32, 12620), (64, 252), (128, 36), (5, 3079916325470486818591), (31, 192372668722667997189)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 5, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9920, SeedThirteen.chiefBound4960, SeedThirteen.chiefBound2480, SeedThirteen.chiefBound1240, SeedThirteen.chiefBound620, SeedThirteen.chiefBound310, SeedThirteen.chiefBound155, SeedFourteen.chiefBound3968, SeedThirteen.chiefBound640, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound19968 : ChiefCostBound 19968 239978631361828726442948969202728267447055516 :=
  chiefCostBound_edges [(2, 554897016210684135672893103823516), (4, 319166609051148611202460), (8, 23765804896515868), (16, 106557486044), (32, 15788860), (64, 32460), (128, 588), (256, 28), (512, 4), (3, 107446079707399499988824882259016311656461), (13, 20849971436190583168354399523057858515971)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9984, SeedFourteen.chiefBound4992, SeedThirteen.chiefBound2496, SeedThirteen.chiefBound1248, SeedThirteen.chiefBound624, SeedThirteen.chiefBound312, SeedThirteen.chiefBound156, SeedThirteen.chiefBound78, SeedThirteen.chiefBound39, ordinaryChiefBound6656, ordinaryChiefBound1536, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20160 : ChiefCostBound 20160 105569266666588261389926 :=
  chiefCostBound_edges [(2, 129682273680465062), (4, 5157993075014), (8, 2874548454), (16, 13935202), (32, 175950), (64, 6738), (3, 55397670257749013500), (9, 65367355130286884), (5, 9703702847914527625), (7, 8385678064219214161)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10080, SeedThirteen.chiefBound5040, SeedThirteen.chiefBound2520, SeedThirteen.chiefBound1260, SeedThirteen.chiefBound630, SeedThirteen.chiefBound315, SeedThirteen.chiefBound6720, SeedThirteen.chiefBound2240, SeedFourteen.chiefBound4032, SeedFourteen.chiefBound2880, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20196 : ChiefCostBound 20196 95683135490 :=
  chiefCostBound_edges [(2, 325975290), (4, 7701478), (3, 82611938), (9, 458660), (27, 9284), (11, 13603760), (17, 10924064)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 11, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10098, SeedFourteen.chiefBound5049, SeedThirteen.chiefBound6732, SeedThirteen.chiefBound2244, SeedThirteen.chiefBound748, SeedThirteen.chiefBound1836, SeedThirteen.chiefBound1188, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20280 : ChiefCostBound 20280 2995775522082 :=
  chiefCostBound_edges [(2, 12018227366), (4, 54309970), (8, 1753102), (3, 10850840653), (5, 312673035), (13, 21635502), (169, 23852)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 13, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10140, SeedThirteen.chiefBound5070, SeedThirteen.chiefBound2535, SeedThirteen.chiefBound6760, SeedThirteen.chiefBound4056, SeedThirteen.chiefBound1560, SeedThirteen.chiefBound120, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20328 : ChiefCostBound 20328 1855332781976 :=
  chiefCostBound_edges [(2, 7512771480), (4, 37084840), (8, 1197144), (3, 6699073705), (7, 184220523), (11, 22124886), (121, 26004)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 7, 11, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10164, SeedThirteen.chiefBound5082, SeedThirteen.chiefBound2541, SeedThirteen.chiefBound6776, SeedThirteen.chiefBound2904, SeedThirteen.chiefBound1848, SeedThirteen.chiefBound168, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20400 : ChiefCostBound 20400 1580192862797374 :=
  chiefCostBound_edges [(2, 486388412766), (4, 1980966410), (8, 12377190), (16, 399546), (3, 3020305477129), (5, 40814674594), (25, 19636396), (17, 17719409507)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 5, 5, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10200, SeedFourteen.chiefBound5100, SeedThirteen.chiefBound2550, SeedThirteen.chiefBound1275, SeedFourteen.chiefBound6800, SeedThirteen.chiefBound4080, SeedThirteen.chiefBound816, SeedThirteen.chiefBound1200, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20412 : ChiefCostBound 20412 14553496123433668734012654 :=
  chiefCostBound_edges [(2, 30365141694640779173602), (4, 212960245747313717998), (3, 75999857723974518), (9, 95154519138), (27, 9409920), (81, 23991), (243, 492), (729, 25), (7, 2843444060146068421842)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10206, SeedThirteen.chiefBound5103, SeedThirteen.chiefBound6804, SeedThirteen.chiefBound2268, SeedThirteen.chiefBound756, SeedThirteen.chiefBound252, SeedThirteen.chiefBound84, SeedThirteen.chiefBound28, SeedThirteen.chiefBound2916, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20416 : ChiefCostBound 20416 11764864621107166296 :=
  chiefCostBound_edges [(2, 17329675460376), (4, 1975979128), (8, 1272232), (16, 20048), (32, 280), (64, 40), (11, 310303742191133), (29, 63814085466251)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 11, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10208, SeedThirteen.chiefBound5104, SeedThirteen.chiefBound2552, SeedThirteen.chiefBound1276, SeedThirteen.chiefBound638, SeedThirteen.chiefBound319, SeedFourteen.chiefBound1856, SeedThirteen.chiefBound704, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20448 : ChiefCostBound 20448 419643456893961 :=
  chiefCostBound_edges [(2, 31687165385), (4, 12065857), (8, 134327), (16, 1145), (32, 119), (3, 1085024630484), (9, 8430760711), (71, 38399117412)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10224, SeedThirteen.chiefBound5112, SeedThirteen.chiefBound2556, SeedThirteen.chiefBound1278, SeedThirteen.chiefBound639, ordinaryChiefBound6816, ordinaryChiefBound2272, SeedThirteen.chiefBound288, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20520 : ChiefCostBound 20520 21747954648270 :=
  chiefCostBound_edges [(2, 58905948586), (4, 257681754), (8, 5899782), (3, 10193971758), (9, 36668760), (27, 357304), (5, 2724898176), (19, 1700324080)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10260, SeedFourteen.chiefBound5130, SeedFourteen.chiefBound2565, SeedThirteen.chiefBound6840, SeedThirteen.chiefBound2280, SeedThirteen.chiefBound760, SeedFourteen.chiefBound4104, SeedThirteen.chiefBound1080, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20580 : ChiefCostBound 20580 1746279977941452 :=
  chiefCostBound_edges [(2, 5587693849292), (4, 88905689588), (3, 4095555567164), (5, 127360926702), (7, 730928606), (49, 96980), (343, 460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 7, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10290, SeedThirteen.chiefBound5145, SeedThirteen.chiefBound6860, SeedThirteen.chiefBound4116, SeedThirteen.chiefBound2940, SeedThirteen.chiefBound420, SeedThirteen.chiefBound60, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20592 : ChiefCostBound 20592 32209439504750 :=
  chiefCostBound_edges [(2, 11183782254), (4, 55918138), (8, 409950), (16, 17346), (3, 62167070296), (9, 343576840), (11, 2824473889), (13, 2527913105)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10296, SeedThirteen.chiefBound5148, SeedThirteen.chiefBound2574, SeedThirteen.chiefBound1287, SeedThirteen.chiefBound6864, SeedThirteen.chiefBound2288, SeedThirteen.chiefBound1872, SeedThirteen.chiefBound1584, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
