module

public import Erdos1160.FifteenOrdinaryChiefBounds18

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound31212 : ChiefCostBound 31212 1490727042479 :=
  chiefCostBound_edges [(2, 3793490725), (4, 93373643), (3, 1276773566), (9, 6148277), (27, 128334), (17, 13603760), (289, 46728)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 17, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15606, SeedThirteen.chiefBound7803, SeedFourteen.chiefBound10404, SeedThirteen.chiefBound3468, SeedThirteen.chiefBound1156, SeedThirteen.chiefBound1836, SeedThirteen.chiefBound108, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31248 : ChiefCostBound 31248 129097913341410 :=
  chiefCostBound_edges [(2, 30130675794), (4, 158101718), (8, 765630), (16, 35234), (3, 212217305850), (9, 1204909686), (7, 7099343065), (31, 2022234697)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 7, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15624, SeedThirteen.chiefBound7812, SeedThirteen.chiefBound3906, SeedThirteen.chiefBound1953, ordinaryChiefBound10416, SeedThirteen.chiefBound3472, SeedFourteen.chiefBound4464, SeedThirteen.chiefBound1008, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31320 : ChiefCostBound 31320 46034816919330 :=
  chiefCostBound_edges [(2, 130363554686), (4, 423593034), (8, 10251862), (3, 21244598658), (9, 70967550), (27, 711154), (5, 3677542576), (29, 1700324080)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 5, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15660, SeedThirteen.chiefBound7830, SeedThirteen.chiefBound3915, SeedFourteen.chiefBound10440, SeedThirteen.chiefBound3480, SeedThirteen.chiefBound1160, ordinaryChiefBound6264, SeedThirteen.chiefBound1080, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31360 : ChiefCostBound 31360 155452415356015160457218151215 :=
  chiefCostBound_edges [(2, 5400645057250600959791), (4, 10167580250151215), (8, 698794402543), (16, 564380887), (32, 4774845), (64, 80493), (128, 5395), (5, 5075970430004322927088274), (7, 851237834954680902902948), (49, 192372668722667997189)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 5, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15680, SeedThirteen.chiefBound7840, SeedThirteen.chiefBound3920, SeedThirteen.chiefBound1960, SeedThirteen.chiefBound980, SeedThirteen.chiefBound490, SeedThirteen.chiefBound245, ordinaryChiefBound6272, SeedThirteen.chiefBound4480, SeedThirteen.chiefBound640, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31416 : ChiefCostBound 31416 823030283504 :=
  chiefCostBound_edges [(2, 3269469856), (4, 11752720), (8, 379120), (3, 3039910590), (7, 55957836), (11, 38451480), (17, 22124886)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 7, 11, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15708, SeedThirteen.chiefBound7854, SeedThirteen.chiefBound3927, SeedFourteen.chiefBound10472, SeedFourteen.chiefBound4488, SeedFourteen.chiefBound2856, SeedThirteen.chiefBound1848, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31500 : ChiefCostBound 31500 157394886877184482 :=
  chiefCostBound_edges [(2, 360156530802750), (4, 3391448496738), (3, 124392560412500), (9, 278612791298), (5, 141364665432), (25, 13935202), (125, 23991), (7, 3594210759259)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 5, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15750, SeedThirteen.chiefBound7875, SeedFourteen.chiefBound10500, SeedThirteen.chiefBound3500, SeedThirteen.chiefBound6300, SeedThirteen.chiefBound1260, SeedThirteen.chiefBound252, SeedThirteen.chiefBound4500, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31584 : ChiefCostBound 31584 10438113870895882 :=
  chiefCostBound_edges [(2, 603574099786), (4, 194536410), (8, 1519478), (16, 10530), (32, 702), (3, 31882437947622), (7, 544924128948), (47, 68968532948)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 7, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15792, SeedFourteen.chiefBound7896, SeedFourteen.chiefBound3948, SeedFourteen.chiefBound1974, SeedFourteen.chiefBound987, ordinaryChiefBound10528, SeedThirteen.chiefBound4512, SeedThirteen.chiefBound672, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31680 : ChiefCostBound 31680 218846420290435387732574 :=
  chiefCostBound_edges [(2, 244797664613337118), (4, 9477004351102), (8, 4694837310), (16, 22770026), (32, 245790), (64, 9730), (3, 123538767171706765328), (9, 160425773633932272), (5, 13207265775138652369), (11, 8385678064219214161)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15840, SeedThirteen.chiefBound7920, SeedThirteen.chiefBound3960, SeedThirteen.chiefBound1980, SeedThirteen.chiefBound990, SeedThirteen.chiefBound495, SeedFourteen.chiefBound10560, SeedThirteen.chiefBound3520, SeedThirteen.chiefBound6336, SeedFourteen.chiefBound2880, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31740 : ChiefCostBound 31740 243598323326 :=
  chiefCostBound_edges [(2, 438941370), (4, 14162982), (3, 1823642861), (5, 17373269), (23, 401924), (529, 460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 23, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15870, SeedThirteen.chiefBound7935, SeedFourteen.chiefBound10580, SeedThirteen.chiefBound6348, SeedThirteen.chiefBound1380, SeedThirteen.chiefBound60, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31752 : ChiefCostBound 31752 1555853582131590336 :=
  chiefCostBound_edges [(2, 2148998154345952), (4, 7034615284912), (8, 83625217472), (3, 27960862976007), (9, 13038959544), (27, 49064091), (81, 453266), (7, 35221171258686), (49, 30226266750)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 3, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15876, SeedThirteen.chiefBound7938, SeedThirteen.chiefBound3969, SeedFourteen.chiefBound10584, SeedThirteen.chiefBound3528, SeedThirteen.chiefBound1176, SeedThirteen.chiefBound392, SeedThirteen.chiefBound4536, SeedThirteen.chiefBound648, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31824 : ChiefCostBound 31824 76173161134970 :=
  chiefCostBound_edges [(2, 19647394602), (4, 101731054), (8, 560430), (16, 24882), (3, 134213151946), (9, 782814886), (13, 3513210137), (17, 2824473889)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 13, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15912, SeedThirteen.chiefBound7956, SeedThirteen.chiefBound3978, SeedThirteen.chiefBound1989, ordinaryChiefBound10608, chiefBound3536, SeedThirteen.chiefBound2448, SeedThirteen.chiefBound1872, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound31920 : ChiefCostBound 31920 1557014313856848 :=
  chiefCostBound_edges [(2, 381741403056), (4, 1531306560), (8, 7635920), (16, 246320), (3, 3145722180318), (5, 70535234574), (7, 51044167384), (19, 10047531004)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 5, 7, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound15960, SeedThirteen.chiefBound7980, SeedThirteen.chiefBound3990, SeedThirteen.chiefBound1995, SeedFourteen.chiefBound10640, SeedFourteen.chiefBound6384, SeedThirteen.chiefBound4560, SeedThirteen.chiefBound1680, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32016 : ChiefCostBound 32016 1275627231460 :=
  chiefCostBound_edges [(2, 261442884), (4, 2051660), (8, 10140), (16, 676), (3, 8167396444), (23, 34324732), (29, 26390740)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 23, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound16008, SeedFourteen.chiefBound8004, SeedFourteen.chiefBound4002, SeedFourteen.chiefBound2001, ordinaryChiefBound10672, SeedThirteen.chiefBound1392, SeedThirteen.chiefBound1104, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32032 : ChiefCostBound 32032 79295943705727390 :=
  chiefCostBound_edges [(2, 4741396202526), (4, 1693824750), (8, 13370090), (16, 99570), (32, 6638), (7, 2743018914984), (11, 1344638579420), (13, 968728375146)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 7, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound16016, SeedThirteen.chiefBound8008, SeedThirteen.chiefBound4004, SeedThirteen.chiefBound2002, SeedThirteen.chiefBound1001, SeedFourteen.chiefBound4576, SeedThirteen.chiefBound2912, SeedThirteen.chiefBound2464, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32040 : ChiefCostBound 32040 242245137258 :=
  chiefCostBound_edges [(2, 1425268526), (4, 2950830), (8, 157618), (3, 519398490), (9, 5442454), (5, 16076545), (89, 2244265)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 5, 89] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound16020, SeedThirteen.chiefBound8010, SeedThirteen.chiefBound4005, ordinaryChiefBound10680, ordinaryChiefBound3560, ordinaryChiefBound6408, SeedThirteen.chiefBound360, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32076 : ChiefCostBound 32076 16766972815349486645610902 :=
  chiefCostBound_edges [(2, 33134009900908324956242), (4, 246703879197878272670), (3, 88077859223821766), (9, 110696511734), (27, 10924064), (81, 27767), (243, 556), (729, 29), (11, 2843444060146068421842)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 3, 3, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound16038, SeedThirteen.chiefBound8019, SeedFourteen.chiefBound10692, SeedThirteen.chiefBound3564, SeedThirteen.chiefBound1188, SeedThirteen.chiefBound396, SeedThirteen.chiefBound132, SeedThirteen.chiefBound44, SeedThirteen.chiefBound2916, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32120 : ChiefCostBound 32120 104969744238 :=
  chiefCostBound_edges [(2, 784697042), (4, 1452030), (8, 96802), (5, 6329548), (11, 3743590), (73, 163648)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 11, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound16060, ordinaryChiefBound8030, ordinaryChiefBound4015, ordinaryChiefBound6424, ordinaryChiefBound2920, SeedThirteen.chiefBound440, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32136 : ChiefCostBound 32136 1248968196 :=
  chiefCostBound_edges [(2, 9534860), (4, 22620), (8, 1508), (3, 13744780), (13, 129300), (103, 32460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 13, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound16068, ordinaryChiefBound8034, ordinaryChiefBound4017, ordinaryChiefBound10712, ordinaryChiefBound2472, SeedThirteen.chiefBound312, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32200 : ChiefCostBound 32200 136891518063018 :=
  chiefCostBound_edges [(2, 524536276718), (4, 1370320950), (8, 44223530), (5, 2212226238), (25, 603598), (7, 3655274755), (23, 245833843)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 5, 7, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound16100, SeedThirteen.chiefBound8050, SeedThirteen.chiefBound4025, SeedThirteen.chiefBound6440, SeedThirteen.chiefBound1288, SeedFourteen.chiefBound4600, SeedThirteen.chiefBound1400, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32340 : ChiefCostBound 32340 47794217388448 :=
  chiefCostBound_edges [(2, 114942550336), (4, 1825428672), (3, 114870289370), (5, 2365770572), (7, 460588288), (49, 152912), (11, 730928606)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 7, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound16170, SeedFourteen.chiefBound8085, SeedFourteen.chiefBound10780, SeedThirteen.chiefBound6468, SeedThirteen.chiefBound4620, SeedThirteen.chiefBound660, SeedThirteen.chiefBound2940, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32400 : ChiefCostBound 32400 4363960431875460175046 :=
  chiefCostBound_edges [(2, 673947167489292822), (4, 906041217384674), (8, 3336495984442), (16, 37895197142), (3, 39460013388745157), (9, 9266378411390), (27, 17719409507), (81, 77807114), (5, 103900832083418576), (25, 46337611367390)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 3, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound16200, SeedThirteen.chiefBound8100, SeedThirteen.chiefBound4050, SeedThirteen.chiefBound2025, SeedFourteen.chiefBound10800, SeedThirteen.chiefBound3600, SeedThirteen.chiefBound1200, SeedThirteen.chiefBound400, SeedThirteen.chiefBound6480, SeedThirteen.chiefBound1296, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32604 : ChiefCostBound 32604 9816118560 :=
  chiefCostBound_edges [(2, 21831440), (4, 704240), (3, 73804010), (11, 619520), (13, 528686), (19, 334952)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 11, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound16302, SeedFourteen.chiefBound8151, ordinaryChiefBound10868, SeedThirteen.chiefBound2964, SeedFourteen.chiefBound2508, SeedThirteen.chiefBound1716, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32640 : ChiefCostBound 32640 10444942447832294789748127458 :=
  chiefCostBound_edges [(2, 346751012303775664610), (4, 608388435581794), (8, 40814674594), (16, 31195506), (32, 262190), (64, 4290), (128, 286), (3, 7748651133546395989914958), (5, 480135418511677171128268), (17, 135877865356649307593020)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 5, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound16320, SeedThirteen.chiefBound8160, SeedThirteen.chiefBound4080, SeedThirteen.chiefBound2040, SeedThirteen.chiefBound1020, SeedThirteen.chiefBound510, SeedThirteen.chiefBound255, ordinaryChiefBound10880, SeedFourteen.chiefBound6528, SeedFourteen.chiefBound1920, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound32736 : ChiefCostBound 32736 6511732448928094 :=
  chiefCostBound_edges [(2, 387252452638), (4, 133990350), (8, 1063250), (16, 8190), (32, 546), (3, 20554268494578), (11, 290910104564), (31, 92702172804)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 11, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound16368, SeedFourteen.chiefBound8184, SeedFourteen.chiefBound4092, SeedFourteen.chiefBound2046, SeedFourteen.chiefBound1023, SeedFourteen.chiefBound10912, SeedThirteen.chiefBound2976, SeedThirteen.chiefBound1056, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
