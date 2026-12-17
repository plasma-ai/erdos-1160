module

public import Erdos1160.FifteenOrdinaryChiefBounds14

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound25200 : ChiefCostBound 25200 232547106416261944 :=
  chiefCostBound_edges [(2, 58952632126424), (4, 141364665432), (8, 765376600), (16, 14486088), (3, 159541422766984), (9, 270064312619), (5, 5157993075014), (25, 2022234697), (7, 9266378411390)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 5, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12600, SeedThirteen.chiefBound6300, SeedThirteen.chiefBound3150, SeedThirteen.chiefBound1575, SeedFourteen.chiefBound8400, SeedThirteen.chiefBound2800, SeedThirteen.chiefBound5040, SeedThirteen.chiefBound1008, SeedThirteen.chiefBound3600, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25272 : ChiefCostBound 25272 63820280352116582826 :=
  chiefCostBound_edges [(2, 95212428137140134), (4, 343837035810442), (8, 4728933627286), (3, 42587814718824), (9, 2241633840), (27, 3025977), (81, 32460), (243, 837), (13, 15890346916128786)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 3, 3, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12636, SeedThirteen.chiefBound6318, SeedThirteen.chiefBound3159, SeedFourteen.chiefBound8424, SeedThirteen.chiefBound2808, SeedThirteen.chiefBound936, SeedThirteen.chiefBound312, SeedThirteen.chiefBound104, SeedThirteen.chiefBound1944, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25280 : ChiefCostBound 25280 83826509225937899804 :=
  chiefCostBound_edges [(2, 92062208201052), (4, 9697875580), (8, 4343404), (16, 65468), (32, 588), (64, 84), (5, 3269005052971983), (79, 32194614481925)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 5, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12640, SeedThirteen.chiefBound6320, SeedThirteen.chiefBound3160, SeedThirteen.chiefBound1580, SeedThirteen.chiefBound790, SeedThirteen.chiefBound395, ordinaryChiefBound5056, SeedThirteen.chiefBound320, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25308 : ChiefCostBound 25308 797702522 :=
  chiefCostBound_edges [(2, 1569150), (4, 81314), (3, 2349128), (9, 51104), (19, 62451), (37, 36567)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 19, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12654, SeedFourteen.chiefBound6327, ordinaryChiefBound8436, SeedFourteen.chiefBound2812, ordinaryChiefBound1332, SeedThirteen.chiefBound684, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25344 : ChiefCostBound 25344 1077364555074190686271580824517459665 :=
  chiefCostBound_edges [(2, 332620364721291183219141329), (4, 13207265775138652369), (8, 31908506359761), (16, 2527913105), (32, 2819977), (64, 27767), (128, 725), (256, 59), (3, 430008234725003120283712229716100), (9, 360112601555264013369357705739), (11, 125338337657603901119730636808740)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12672, SeedThirteen.chiefBound6336, SeedThirteen.chiefBound3168, SeedThirteen.chiefBound1584, SeedThirteen.chiefBound792, SeedThirteen.chiefBound396, SeedThirteen.chiefBound198, SeedThirteen.chiefBound99, SeedFourteen.chiefBound8448, SeedFourteen.chiefBound2816, chiefBound2304, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25480 : ChiefCostBound 25480 48492541901562 :=
  chiefCostBound_edges [(2, 190411210622), (4, 677048982), (8, 21868106), (5, 2865211711), (7, 547134318), (49, 204610), (13, 564380887)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 7, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12740, SeedThirteen.chiefBound6370, SeedThirteen.chiefBound3185, SeedThirteen.chiefBound5096, SeedThirteen.chiefBound3640, SeedThirteen.chiefBound520, SeedThirteen.chiefBound1960, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25500 : ChiefCostBound 25500 1717216814156610 :=
  chiefCostBound_edges [(2, 4117366310190), (4, 65409559346), (3, 4065289601868), (5, 1980966410), (25, 262190), (125, 652), (17, 8574806630)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 5, 5, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12750, SeedThirteen.chiefBound6375, ordinaryChiefBound8500, SeedFourteen.chiefBound5100, SeedThirteen.chiefBound1020, SeedThirteen.chiefBound204, SeedThirteen.chiefBound1500, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25520 : ChiefCostBound 25520 38025296711694 :=
  chiefCostBound_edges [(2, 8231170878), (4, 62946738), (8, 278550), (16, 18570), (5, 1975979128), (11, 699816130), (29, 90887056)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5, 11, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12760, SeedFourteen.chiefBound6380, SeedFourteen.chiefBound3190, SeedFourteen.chiefBound1595, SeedThirteen.chiefBound5104, SeedThirteen.chiefBound2320, SeedThirteen.chiefBound880, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25536 : ChiefCostBound 25536 744780676967033118158 :=
  chiefCostBound_edges [(2, 1090972375977550), (4, 70535234574), (8, 44996670), (16, 371618), (32, 5070), (64, 338), (3, 1144987957426329474), (7, 39808353741575908), (19, 13633463438858068)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 7, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12768, SeedFourteen.chiefBound6384, SeedFourteen.chiefBound3192, SeedThirteen.chiefBound1596, SeedThirteen.chiefBound798, SeedThirteen.chiefBound399, ordinaryChiefBound8512, SeedThirteen.chiefBound3648, SeedThirteen.chiefBound1344, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25560 : ChiefCostBound 25560 141230727270 :=
  chiefCostBound_edges [(2, 805550306), (4, 2099790), (8, 108370), (3, 341194332), (9, 3553588), (5, 12065857), (71, 2244265)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound12780, ordinaryChiefBound6390, ordinaryChiefBound3195, ordinaryChiefBound8520, ordinaryChiefBound2840, SeedThirteen.chiefBound5112, SeedThirteen.chiefBound360, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25704 : ChiefCostBound 25704 22600798258926 :=
  chiefCostBound_edges [(2, 61508402794), (4, 258635178), (8, 5930166), (3, 10680109134), (9, 38451480), (27, 380536), (7, 2556449872), (17, 1824611232)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 7, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12852, SeedThirteen.chiefBound6426, SeedThirteen.chiefBound3213, SeedFourteen.chiefBound8568, SeedFourteen.chiefBound2856, SeedThirteen.chiefBound952, SeedThirteen.chiefBound3672, SeedThirteen.chiefBound1512, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25740 : ChiefCostBound 25740 692958307228 :=
  chiefCostBound_edges [(2, 1826681092), (4, 38383612), (3, 1342392880), (9, 9424562), (5, 55918138), (11, 28330006), (13, 22770026)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12870, SeedThirteen.chiefBound6435, SeedFourteen.chiefBound8580, SeedFourteen.chiefBound2860, SeedThirteen.chiefBound5148, SeedThirteen.chiefBound2340, SeedThirteen.chiefBound1980, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25760 : ChiefCostBound 25760 102279192631163182 :=
  chiefCostBound_edges [(2, 5971926806318), (4, 2212226238), (8, 17186378), (16, 127050), (32, 8470), (5, 4900790318430), (7, 3312816483156), (23, 304402797156)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 5, 7, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12880, SeedThirteen.chiefBound6440, SeedThirteen.chiefBound3220, SeedThirteen.chiefBound1610, SeedThirteen.chiefBound805, SeedFourteen.chiefBound5152, SeedFourteen.chiefBound3680, SeedThirteen.chiefBound1120, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25872 : ChiefCostBound 25872 1861178327402596 :=
  chiefCostBound_edges [(2, 574008001476), (4, 2365770572), (8, 15019420), (16, 484900), (3, 3692244379537), (7, 25897585510), (49, 14061700), (11, 49162977043)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 7, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12936, SeedThirteen.chiefBound6468, SeedThirteen.chiefBound3234, SeedThirteen.chiefBound1617, SeedFourteen.chiefBound8624, SeedThirteen.chiefBound3696, SeedThirteen.chiefBound528, SeedThirteen.chiefBound2352, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25920 : ChiefCostBound 25920 7412179982184637641266720848 :=
  chiefCostBound_edges [(2, 4910330148542290489680), (4, 103900832083418576), (8, 33100243652752), (16, 88491406544), (32, 707978672), (64, 16020752), (3, 49290405349737898855024), (9, 8385678064219214161), (27, 11323105101106364), (81, 32194614481925), (5, 815580306888591116739326)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12960, SeedThirteen.chiefBound6480, SeedThirteen.chiefBound3240, SeedThirteen.chiefBound1620, SeedThirteen.chiefBound810, SeedThirteen.chiefBound405, SeedFourteen.chiefBound8640, SeedFourteen.chiefBound2880, SeedThirteen.chiefBound960, SeedThirteen.chiefBound320, SeedThirteen.chiefBound5184, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26000 : ChiefCostBound 26000 1589628182580088400 :=
  chiefCostBound_edges [(2, 416266868728400), (4, 1658464006544), (8, 8486877216), (16, 274791888), (5, 1324336342325), (25, 122758930), (125, 203725), (13, 6011578314464)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5, 5, 5, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13000, SeedFourteen.chiefBound6500, SeedFourteen.chiefBound3250, SeedThirteen.chiefBound1625, SeedThirteen.chiefBound5200, SeedThirteen.chiefBound1040, SeedThirteen.chiefBound208, SeedThirteen.chiefBound2000, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26040 : ChiefCostBound 26040 1345969609968 :=
  chiefCostBound_edges [(2, 5257167648), (4, 17665040), (8, 569840), (3, 4895221662), (5, 95849226), (7, 79213812), (31, 10761756)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 7, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound13020, ordinaryChiefBound6510, SeedFourteen.chiefBound3255, SeedFourteen.chiefBound8680, SeedFourteen.chiefBound5208, SeedFourteen.chiefBound3720, SeedThirteen.chiefBound840, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26100 : ChiefCostBound 26100 4495145366416 :=
  chiefCostBound_edges [(2, 9506842080), (4, 211993728), (3, 7505769854), (9, 52281983), (5, 108328886), (25, 49907), (29, 26388434)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 5, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13050, SeedFourteen.chiefBound6525, SeedFourteen.chiefBound8700, SeedFourteen.chiefBound2900, SeedThirteen.chiefBound5220, SeedThirteen.chiefBound1044, SeedThirteen.chiefBound900, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26112 : ChiefCostBound 26112 423873511018495761175584880379968718694997196 :=
  chiefCostBound_edges [(2, 912473829037404886653398737727180), (4, 480135418511677171128268), (8, 33716186819955788), (16, 138245099148), (32, 19636396), (64, 36764), (128, 652), (256, 28), (512, 4), (3, 201739001081200532683587440010785085220881), (17, 20849971436190583168354399523057858515971)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13056, SeedFourteen.chiefBound6528, SeedFourteen.chiefBound3264, SeedThirteen.chiefBound1632, SeedThirteen.chiefBound816, SeedThirteen.chiefBound408, SeedThirteen.chiefBound204, SeedThirteen.chiefBound102, SeedThirteen.chiefBound51, ordinaryChiefBound8704, ordinaryChiefBound1536, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26208 : ChiefCostBound 26208 450835827509030614 :=
  chiefCostBound_edges [(2, 17204444404470), (4, 7308121302), (8, 35815154), (16, 322830), (32, 13202), (3, 499143604673860), (9, 1344638579420), (7, 36078450960353), (13, 24860767795337)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13104, SeedThirteen.chiefBound6552, SeedThirteen.chiefBound3276, SeedThirteen.chiefBound1638, SeedThirteen.chiefBound819, SeedFourteen.chiefBound8736, SeedThirteen.chiefBound2912, SeedThirteen.chiefBound3744, SeedThirteen.chiefBound2016, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26244 : ChiefCostBound 26244 13558765257965913704582224330691815114499226894 :=
  chiefCostBound_edges [(2, 16096040615265386855354935362356127269102706), (4, 64878470759165072372774275094001386574058), (3, 133253599180622452180156742857434), (9, 2843444060146068421842), (27, 43771610976750), (81, 161097354), (243, 46728), (729, 348), (2187, 21), (6561, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 3, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound13122, ordinaryChiefBound6561, chiefBound8748, SeedThirteen.chiefBound2916, SeedThirteen.chiefBound972, SeedThirteen.chiefBound324, SeedThirteen.chiefBound108, SeedThirteen.chiefBound36, SeedThirteen.chiefBound12, SeedThirteen.chiefBound4, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26400 : ChiefCostBound 26400 13172876308439410972 :=
  chiefCostBound_edges [(2, 454391511244444), (4, 180186948732), (8, 759172052), (16, 6238020), (32, 201468), (3, 12403545274361631), (5, 261243985502992), (25, 92702172804), (11, 225559200909027)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 5, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13200, SeedThirteen.chiefBound6600, SeedThirteen.chiefBound3300, SeedThirteen.chiefBound1650, SeedThirteen.chiefBound825, SeedFourteen.chiefBound8800, SeedThirteen.chiefBound5280, SeedThirteen.chiefBound1056, SeedThirteen.chiefBound2400, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26460 : ChiefCostBound 26460 1059556577440822 :=
  chiefCostBound_edges [(2, 2782654667042), (4, 29358032894), (3, 315963594220), (9, 730928606), (27, 4774845), (5, 72345197689), (7, 16003902466), (49, 8734544)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 5, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13230, SeedThirteen.chiefBound6615, SeedFourteen.chiefBound8820, SeedThirteen.chiefBound2940, SeedThirteen.chiefBound980, SeedThirteen.chiefBound5292, SeedThirteen.chiefBound3780, SeedThirteen.chiefBound540, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26496 : ChiefCostBound 26496 948813251875059951716832617 :=
  chiefCostBound_edges [(2, 33672375887648270185), (4, 64037847579753), (8, 4809865769), (16, 4161697), (32, 41591), (64, 809), (128, 71), (3, 836819823347709290796820), (9, 1573814262180316341015), (23, 83976502993108997255460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 3, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13248, SeedThirteen.chiefBound6624, SeedThirteen.chiefBound3312, SeedThirteen.chiefBound1656, SeedThirteen.chiefBound828, SeedThirteen.chiefBound414, SeedThirteen.chiefBound207, SeedFourteen.chiefBound8832, SeedFourteen.chiefBound2944, SeedFourteen.chiefBound1152, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
