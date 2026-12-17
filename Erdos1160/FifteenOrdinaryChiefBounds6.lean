module

public import Erdos1160.FifteenOrdinaryChiefBounds5

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound7704 : ChiefCostBound 7704 20658121 :=
  chiefCostBound_edges [(2, 243191), (4, 1397), (8, 155), (3, 133604), (9, 3939), (107, 16980)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 107] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3852, SeedFourteen.chiefBound1926, SeedFourteen.chiefBound963, ordinaryChiefBound2568, ordinaryChiefBound856, SeedThirteen.chiefBound72, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7752 : ChiefCostBound 7752 102948180 :=
  chiefCostBound_edges [(2, 825788), (4, 7020), (8, 468), (3, 1090492), (17, 38916), (19, 36764)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 17, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3876, SeedThirteen.chiefBound1938, SeedThirteen.chiefBound969, ordinaryChiefBound2584, SeedThirteen.chiefBound456, SeedThirteen.chiefBound408, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7872 : ChiefCostBound 7872 172224312020044652 :=
  chiefCostBound_edges [(2, 439726403244), (4, 53731660), (8, 62588), (16, 1036), (32, 28), (64, 4), (3, 656652325973801), (41, 25484056416899)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3936, SeedFourteen.chiefBound1968, SeedThirteen.chiefBound984, SeedThirteen.chiefBound492, SeedThirteen.chiefBound246, SeedThirteen.chiefBound123, ordinaryChiefBound2624, SeedThirteen.chiefBound192, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7904 : ChiefCostBound 7904 8416811580704 :=
  chiefCostBound_edges [(2, 991355904), (4, 797104), (8, 12776), (16, 224), (32, 32), (13, 1076088659), (19, 695719181)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3952, SeedThirteen.chiefBound1976, SeedThirteen.chiefBound988, SeedThirteen.chiefBound494, SeedThirteen.chiefBound247, SeedThirteen.chiefBound608, SeedThirteen.chiefBound416, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound7936 : ChiefCostBound 7936 3983735830581453452283208621599 :=
  chiefCostBound_edges [(2, 3079916325470486818591), (4, 356198177793951), (8, 2127463391), (16, 528319), (32, 1431), (64, 49), (128, 3), (256, 1), (31, 190686502426271208143061249)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3968, SeedThirteen.chiefBound1984, SeedThirteen.chiefBound992, SeedThirteen.chiefBound496, SeedThirteen.chiefBound248, SeedThirteen.chiefBound124, SeedThirteen.chiefBound62, SeedThirteen.chiefBound31, SeedFourteen.chiefBound256, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8030 : ChiefCostBound 8030 1452030 :=
  chiefCostBound_edges [(2, 96802), (5, 588), (11, 546), (73, 112)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 11, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound4015, ordinaryChiefBound1606, ordinaryChiefBound730, SeedThirteen.chiefBound110, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8034 : ChiefCostBound 8034 22620 :=
  chiefCostBound_edges [(2, 1508), (3, 812), (13, 28), (103, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 13, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound4017, ordinaryChiefBound2678, ordinaryChiefBound618, SeedThirteen.chiefBound78, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8036 : ChiefCostBound 8036 402776481 :=
  chiefCostBound_edges [(2, 1483125), (4, 98923), (7, 24824), (49, 59), (41, 8054)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 7, 7, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4018, SeedFourteen.chiefBound2009, SeedThirteen.chiefBound1148, SeedThirteen.chiefBound164, SeedThirteen.chiefBound196, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8064 : ChiefCostBound 8064 235470292758703813726112137 :=
  chiefCostBound_edges [(2, 9703702847914527625), (4, 24860767795337), (8, 2022234697), (16, 2429121), (32, 23991), (64, 697), (128, 55), (3, 167544013391247811423828), (9, 251043000411257457415), (7, 83976502993108997255460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4032, SeedThirteen.chiefBound2016, SeedThirteen.chiefBound1008, SeedThirteen.chiefBound504, SeedThirteen.chiefBound252, SeedThirteen.chiefBound126, SeedThirteen.chiefBound63, SeedFourteen.chiefBound2688, SeedThirteen.chiefBound896, SeedFourteen.chiefBound1152, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8096 : ChiefCostBound 8096 9742767223194 :=
  chiefCostBound_edges [(2, 1137688090), (4, 885898), (8, 14126), (16, 238), (32, 34), (11, 1383489751), (23, 590457931)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4048, SeedThirteen.chiefBound2024, SeedThirteen.chiefBound1012, SeedThirteen.chiefBound506, SeedThirteen.chiefBound253, SeedThirteen.chiefBound736, SeedThirteen.chiefBound352, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8120 : ChiefCostBound 8120 4087899822 :=
  chiefCostBound_edges [(2, 31375538), (4, 189870), (8, 12658), (5, 880732), (7, 711154), (29, 96628)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 7, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4060, SeedThirteen.chiefBound2030, SeedThirteen.chiefBound1015, ordinaryChiefBound1624, SeedThirteen.chiefBound1160, SeedThirteen.chiefBound280, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8208 : ChiefCostBound 8208 5456543537536 :=
  chiefCostBound_edges [(2, 2724898176), (4, 14605920), (8, 164752), (16, 7552), (3, 3908654209), (9, 21756772), (27, 293491), (19, 3461620856)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4104, SeedThirteen.chiefBound2052, SeedThirteen.chiefBound1026, SeedThirteen.chiefBound513, SeedThirteen.chiefBound2736, SeedThirteen.chiefBound912, SeedThirteen.chiefBound304, SeedThirteen.chiefBound432, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8436 : ChiefCostBound 8436 2349128 :=
  chiefCostBound_edges [(2, 10920), (4, 728), (3, 51104), (19, 972), (37, 684)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 19, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4218, SeedFourteen.chiefBound2109, SeedFourteen.chiefBound2812, SeedFourteen.chiefBound444, SeedThirteen.chiefBound228, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8500 : ChiefCostBound 8500 4065289601868 :=
  chiefCostBound_edges [(2, 16770577244), (4, 542371892), (5, 13421843), (25, 5018), (125, 35), (17, 54047768)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 5, 5, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4250, SeedThirteen.chiefBound2125, SeedFourteen.chiefBound1700, SeedThirteen.chiefBound340, SeedThirteen.chiefBound68, SeedThirteen.chiefBound500, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8512 : ChiefCostBound 8512 1144987957426329474 :=
  chiefCostBound_edges [(2, 3096957201026), (4, 382876290), (8, 448882), (16, 7334), (32, 182), (64, 26), (7, 140474820681363), (19, 40682366391687)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 7, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4256, SeedFourteen.chiefBound2128, SeedThirteen.chiefBound1064, SeedThirteen.chiefBound532, SeedThirteen.chiefBound266, SeedThirteen.chiefBound133, SeedThirteen.chiefBound1216, SeedThirteen.chiefBound448, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8520 : ChiefCostBound 8520 341194332 :=
  chiefCostBound_edges [(2, 2616212), (4, 14820), (8, 988), (3, 3553588), (5, 94868), (71, 23852)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound4260, ordinaryChiefBound2130, ordinaryChiefBound1065, ordinaryChiefBound2840, SeedThirteen.chiefBound1704, SeedThirteen.chiefBound120, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8550 : ChiefCostBound 8550 3974605480 :=
  chiefCostBound_edges [(2, 83171448), (3, 14919580), (9, 180683), (5, 405630), (25, 781), (19, 359698)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 5, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound4275, SeedThirteen.chiefBound2850, SeedThirteen.chiefBound950, SeedThirteen.chiefBound1710, SeedThirteen.chiefBound342, SeedThirteen.chiefBound450, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8704 : ChiefCostBound 8704 201739001081200532683587440010785085220881 :=
  chiefCostBound_edges [(2, 839571285103942636812358464529), (4, 860205998159977404945), (8, 116994578668817), (16, 938534545), (32, 261521), (64, 969), (128, 35), (256, 3), (512, 1), (17, 17900250981552788648560562897971839489)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4352, SeedFourteen.chiefBound2176, SeedFourteen.chiefBound1088, SeedThirteen.chiefBound544, SeedThirteen.chiefBound272, SeedThirteen.chiefBound136, SeedThirteen.chiefBound68, SeedThirteen.chiefBound34, SeedThirteen.chiefBound17, ordinaryChiefBound512, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8892 : ChiefCostBound 8892 121931402 :=
  chiefCostBound_edges [(2, 615870), (4, 27746), (3, 619520), (9, 12776), (13, 36567), (19, 29811)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4446, SeedThirteen.chiefBound2223, SeedThirteen.chiefBound2964, SeedThirteen.chiefBound988, SeedThirteen.chiefBound684, SeedThirteen.chiefBound468, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound8960 : ChiefCostBound 8960 1410957673951162526198827763222436 :=
  chiefCostBound_edges [(2, 851237834954680902902948), (4, 65367355130286884), (8, 304402797156), (16, 45738244), (32, 96628), (64, 1748), (128, 84), (256, 12), (5, 196365312751466758161237612039), (7, 145767191352587395217155493893)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound4480, SeedThirteen.chiefBound2240, SeedThirteen.chiefBound1120, SeedThirteen.chiefBound560, SeedThirteen.chiefBound280, SeedThirteen.chiefBound140, SeedThirteen.chiefBound70, SeedThirteen.chiefBound35, chiefBound1792, chiefBound1280, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9020 : ChiefCostBound 9020 157721298 :=
  chiefCostBound_edges [(2, 506430), (4, 33762), (5, 35132), (11, 20210), (41, 2840)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound4510, ordinaryChiefBound2255, ordinaryChiefBound1804, ordinaryChiefBound820, SeedThirteen.chiefBound220, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9048 : ChiefCostBound 9048 140282214 :=
  chiefCostBound_edges [(2, 1113290), (4, 8190), (8, 546), (3, 1494154), (13, 49676), (29, 32460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 13, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4524, SeedThirteen.chiefBound2262, SeedThirteen.chiefBound1131, ordinaryChiefBound3016, SeedThirteen.chiefBound696, SeedThirteen.chiefBound312, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9108 : ChiefCostBound 9108 138658958 :=
  chiefCostBound_edges [(2, 669150), (4, 30466), (3, 685082), (9, 14126), (11, 41591), (23, 27767)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound4554, SeedFourteen.chiefBound2277, SeedThirteen.chiefBound3036, SeedThirteen.chiefBound1012, SeedThirteen.chiefBound828, SeedThirteen.chiefBound396, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound9152 : ChiefCostBound 9152 1024839198668205032 :=
  chiefCostBound_edges [(2, 2743018914984), (4, 343576840), (8, 403768), (16, 6656), (32, 168), (64, 24), (11, 78870369491469), (13, 63814085466251)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4576, SeedThirteen.chiefBound2288, SeedThirteen.chiefBound1144, SeedThirteen.chiefBound572, SeedThirteen.chiefBound286, SeedThirteen.chiefBound143, SeedThirteen.chiefBound832, SeedThirteen.chiefBound704, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
