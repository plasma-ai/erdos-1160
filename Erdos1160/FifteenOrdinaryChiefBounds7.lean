module

public import Erdos1160.FifteenOrdinaryChiefBounds6

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound9184 : ChiefCostBound 9184 21970203376656 :=
  chiefCostBound_edges [(2, 2454371056), (4, 1597216), (8, 24824), (16, 336), (32, 48), (7, 3299626921), (41, 412228295)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 7, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4592, SeedThirteen.chiefBound2296, SeedThirteen.chiefBound1148, SeedThirteen.chiefBound574, SeedThirteen.chiefBound287, SeedFourteen.chiefBound1312, SeedThirteen.chiefBound224, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9200 : ChiefCostBound 9200 8192895527995 :=
  chiefCostBound_edges [(2, 3655274755), (4, 28523669), (8, 251211), (16, 16773), (5, 405075700), (25, 363575), (23, 77807114)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5, 5, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4600, SeedThirteen.chiefBound2300, SeedThirteen.chiefBound1150, SeedThirteen.chiefBound575, SeedThirteen.chiefBound1840, SeedThirteen.chiefBound368, SeedThirteen.chiefBound400, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9234 : ChiefCostBound 9234 388432053918718 :=
  chiefCostBound_edges [(2, 5752612647730), (3, 907431226), (9, 164752), (27, 781), (81, 28), (243, 3), (19, 382049275566)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 3, 3, 3, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound4617, SeedThirteen.chiefBound3078, SeedThirteen.chiefBound1026, SeedThirteen.chiefBound342, SeedThirteen.chiefBound114, SeedThirteen.chiefBound38, SeedThirteen.chiefBound486, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9296 : ChiefCostBound 9296 16633181506 :=
  chiefCostBound_edges [(2, 5808178), (4, 87782), (8, 630), (16, 90), (7, 2397875), (83, 132391)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 7, 83] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4648, SeedThirteen.chiefBound2324, SeedThirteen.chiefBound1162, SeedThirteen.chiefBound581, ordinaryChiefBound1328, SeedThirteen.chiefBound112, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9440 : ChiefCostBound 9440 40374625247232 :=
  chiefCostBound_edges [(2, 4359512800), (4, 2517904), (8, 38408), (16, 448), (32, 64), (5, 6087671419), (59, 339259909)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 5, 59] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4720, SeedThirteen.chiefBound2360, SeedThirteen.chiefBound1180, SeedThirteen.chiefBound590, SeedThirteen.chiefBound295, ordinaryChiefBound1888, SeedThirteen.chiefBound160, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9480 : ChiefCostBound 9480 415774500 :=
  chiefCostBound_edges [(2, 3174764), (4, 16380), (8, 1092), (3, 4343404), (5, 103476), (79, 23852)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound4740, ordinaryChiefBound2370, ordinaryChiefBound1185, SeedThirteen.chiefBound3160, ordinaryChiefBound1896, SeedThirteen.chiefBound120, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9540 : ChiefCostBound 9540 398252966 :=
  chiefCostBound_edges [(2, 1384830), (4, 68194), (3, 1557434), (9, 31694), (5, 92531), (53, 22259)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4770, SeedFourteen.chiefBound2385, ordinaryChiefBound3180, SeedFourteen.chiefBound1060, SeedThirteen.chiefBound1908, SeedThirteen.chiefBound180, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9620 : ChiefCostBound 9620 160169858 :=
  chiefCostBound_edges [(2, 494850), (4, 32990), (5, 34502), (13, 16958), (37, 3494)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound4810, ordinaryChiefBound2405, ordinaryChiefBound1924, SeedFourteen.chiefBound740, SeedThirteen.chiefBound260, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9728 : ChiefCostBound 9728 270190146192283024336343366952571178873875 :=
  chiefCostBound_edges [(2, 1085653208402191409971436010003), (4, 1063762803278804311315), (8, 140474820681363), (16, 1076088659), (32, 293491), (64, 1035), (128, 37), (256, 3), (512, 1), (19, 17900250981552788648560562897971839489)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4864, SeedThirteen.chiefBound2432, SeedThirteen.chiefBound1216, SeedThirteen.chiefBound608, SeedThirteen.chiefBound304, SeedThirteen.chiefBound152, SeedThirteen.chiefBound76, SeedThirteen.chiefBound38, SeedThirteen.chiefBound19, ordinaryChiefBound512, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9860 : ChiefCostBound 9860 143253858 :=
  chiefCostBound_edges [(2, 442170), (4, 29478), (5, 31154), (17, 11318), (29, 5018)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 17, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4930, SeedFourteen.chiefBound2465, ordinaryChiefBound1972, SeedThirteen.chiefBound580, SeedThirteen.chiefBound340, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9996 : ChiefCostBound 9996 5919954770 :=
  chiefCostBound_edges [(2, 27780190), (4, 896578), (3, 41860329), (7, 320168), (49, 652), (17, 435157)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 7, 7, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4998, SeedFourteen.chiefBound2499, SeedThirteen.chiefBound3332, SeedThirteen.chiefBound1428, SeedThirteen.chiefBound204, SeedThirteen.chiefBound588, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10064 : ChiefCostBound 10064 7945027054 :=
  chiefCostBound_edges [(2, 2911966), (4, 45242), (8, 378), (16, 54), (17, 673381), (37, 261521)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 17, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5032, SeedFourteen.chiefBound2516, SeedFourteen.chiefBound1258, SeedFourteen.chiefBound629, SeedThirteen.chiefBound592, SeedThirteen.chiefBound272, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10120 : ChiefCostBound 10120 4534340238 :=
  chiefCostBound_edges [(2, 34977642), (4, 190530), (8, 12702), (5, 885898), (11, 483940), (23, 163648)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound5060, ordinaryChiefBound2530, chiefBound1265, SeedThirteen.chiefBound2024, SeedThirteen.chiefBound920, SeedThirteen.chiefBound440, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10304 : ChiefCostBound 10304 2059067561779488734 :=
  chiefCostBound_edges [(2, 4900790318430), (4, 588501406), (8, 603598), (16, 9722), (32, 210), (64, 30), (7, 197302371705239), (23, 40682366391687)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 7, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5152, SeedThirteen.chiefBound2576, SeedThirteen.chiefBound1288, SeedThirteen.chiefBound644, SeedThirteen.chiefBound322, SeedThirteen.chiefBound161, SeedThirteen.chiefBound1472, SeedThirteen.chiefBound448, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10340 : ChiefCostBound 10340 228985002 :=
  chiefCostBound_edges [(2, 646290), (4, 43086), (5, 44294), (11, 25628), (47, 2840)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 11, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5170, SeedFourteen.chiefBound2585, ordinaryChiefBound2068, SeedFourteen.chiefBound940, SeedThirteen.chiefBound220, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10416 : ChiefCostBound 10416 212217305850 :=
  chiefCostBound_edges [(2, 95849226), (4, 765830), (8, 7410), (16, 494), (3, 1204909686), (7, 37231540), (31, 11000596)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 7, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5208, SeedThirteen.chiefBound2604, SeedThirteen.chiefBound1302, SeedThirteen.chiefBound651, SeedThirteen.chiefBound3472, SeedThirteen.chiefBound1488, SeedThirteen.chiefBound336, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10528 : ChiefCostBound 10528 31882437947622 :=
  chiefCostBound_edges [(2, 3514342054), (4, 2036566), (8, 31442), (16, 378), (32, 54), (7, 4132096495), (47, 412228295)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 7, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5264, SeedFourteen.chiefBound2632, SeedFourteen.chiefBound1316, SeedFourteen.chiefBound658, SeedFourteen.chiefBound329, SeedThirteen.chiefBound1504, SeedThirteen.chiefBound224, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10608 : ChiefCostBound 10608 134213151946 :=
  chiefCostBound_edges [(2, 66208218), (4, 539174), (8, 5850), (16, 390), (3, 782814886), (13, 19636396), (17, 15788860)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 13, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5304, SeedThirteen.chiefBound2652, SeedThirteen.chiefBound1326, SeedThirteen.chiefBound663, chiefBound3536, SeedThirteen.chiefBound816, SeedThirteen.chiefBound624, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10672 : ChiefCostBound 10672 8167396444 :=
  chiefCostBound_edges [(2, 2865484), (4, 44636), (8, 364), (16, 52), (23, 484061), (29, 363575)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 23, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5336, SeedFourteen.chiefBound2668, SeedFourteen.chiefBound1334, SeedFourteen.chiefBound667, SeedThirteen.chiefBound464, SeedThirteen.chiefBound368, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10680 : ChiefCostBound 10680 519398490 :=
  chiefCostBound_edges [(2, 3949094), (4, 18330), (8, 1222), (3, 5442454), (5, 114236), (89, 23852)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 89] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5340, SeedThirteen.chiefBound2670, SeedThirteen.chiefBound1335, ordinaryChiefBound3560, ordinaryChiefBound2136, SeedThirteen.chiefBound120, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10712 : ChiefCostBound 10712 13744780 :=
  chiefCostBound_edges [(2, 208412), (4, 812), (8, 116), (13, 3807), (103, 837)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 13, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound5356, ordinaryChiefBound2678, ordinaryChiefBound1339, ordinaryChiefBound824, SeedThirteen.chiefBound104, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10868 : ChiefCostBound 10868 73804010 :=
  chiefCostBound_edges [(2, 264090), (4, 17606), (11, 12776), (13, 10778), (19, 6656)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 11, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5434, SeedFourteen.chiefBound2717, SeedThirteen.chiefBound988, SeedThirteen.chiefBound836, SeedThirteen.chiefBound572, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound10880 : ChiefCostBound 10880 7748651133546395989914958 :=
  chiefCostBound_edges [(2, 488529777644330574), (4, 1619165309646), (8, 208845454), (16, 301438), (32, 5018), (64, 154), (128, 22), (5, 860205998159977404945), (17, 192372668722667997189)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 5, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5440, SeedThirteen.chiefBound2720, SeedThirteen.chiefBound1360, SeedThirteen.chiefBound680, SeedThirteen.chiefBound340, SeedThirteen.chiefBound170, SeedThirteen.chiefBound85, SeedFourteen.chiefBound2176, SeedThirteen.chiefBound640, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound12400 : ChiefCostBound 12400 23162728590851 :=
  chiefCostBound_edges [(2, 8153359243), (4, 62466685), (8, 428267), (16, 28581), (5, 823452076), (25, 528319), (31, 77807114)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5, 5, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound6200, SeedFourteen.chiefBound3100, SeedThirteen.chiefBound1550, SeedThirteen.chiefBound775, SeedThirteen.chiefBound2480, SeedThirteen.chiefBound496, SeedThirteen.chiefBound400, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
