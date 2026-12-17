module

public import Erdos1160.FifteenOrdinaryChiefBounds11

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound20664 : ChiefCostBound 20664 52932739614 :=
  chiefCostBound_edges [(2, 287730538), (4, 1078830), (8, 51954), (3, 153392496), (9, 1597216), (7, 6650017), (41, 2429121)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 7, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10332, SeedThirteen.chiefBound5166, SeedThirteen.chiefBound2583, SeedThirteen.chiefBound6888, SeedThirteen.chiefBound2296, SeedFourteen.chiefBound2952, SeedThirteen.chiefBound504, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20748 : ChiefCostBound 20748 5612918784 :=
  chiefCostBound_edges [(2, 16345680), (4, 527280), (3, 41317482), (7, 619520), (13, 371618), (19, 229484)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 7, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10374, SeedFourteen.chiefBound5187, ordinaryChiefBound6916, SeedThirteen.chiefBound2964, SeedThirteen.chiefBound1596, SeedThirteen.chiefBound1092, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20800 : ChiefCostBound 20800 13037536765563213817461 :=
  chiefCostBound_edges [(2, 20554021989967221), (4, 1324336342325), (8, 880434925), (16, 7187119), (32, 97391), (64, 6513), (5, 239498402653025426), (25, 78870369491469), (13, 100450046338140810)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 5, 5, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10400, SeedThirteen.chiefBound5200, SeedThirteen.chiefBound2600, SeedThirteen.chiefBound1300, SeedThirteen.chiefBound650, SeedThirteen.chiefBound325, SeedThirteen.chiefBound4160, SeedThirteen.chiefBound832, SeedThirteen.chiefBound1600, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20808 : ChiefCostBound 20808 239699657394 :=
  chiefCostBound_edges [(2, 1276773566), (4, 5763886), (8, 264194), (3, 762808251), (9, 8035186), (17, 3459121), (289, 16980)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 17, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10404, SeedThirteen.chiefBound5202, SeedThirteen.chiefBound2601, SeedThirteen.chiefBound6936, SeedThirteen.chiefBound2312, SeedThirteen.chiefBound1224, SeedThirteen.chiefBound72, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20832 : ChiefCostBound 20832 3509429000209594 :=
  chiefCostBound_edges [(2, 212217305850), (4, 95849226), (8, 765830), (16, 7410), (32, 494), (3, 10448416744886), (7, 290910104564), (31, 68968532948)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 7, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound10416, SeedFourteen.chiefBound5208, SeedThirteen.chiefBound2604, SeedThirteen.chiefBound1302, SeedThirteen.chiefBound651, SeedThirteen.chiefBound6944, SeedThirteen.chiefBound2976, SeedThirteen.chiefBound672, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20880 : ChiefCostBound 20880 73696244866738 :=
  chiefCostBound_edges [(2, 21244598658), (4, 108328886), (8, 643230), (16, 28738), (3, 129595956814), (9, 699816130), (5, 6462006209), (29, 1809848465)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 5, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10440, SeedThirteen.chiefBound5220, SeedThirteen.chiefBound2610, SeedThirteen.chiefBound1305, SeedThirteen.chiefBound6960, SeedThirteen.chiefBound2320, ordinaryChiefBound4176, SeedThirteen.chiefBound720, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound20944 : ChiefCostBound 20944 10634514364334 :=
  chiefCostBound_edges [(2, 3039910590), (4, 23734058), (8, 142170), (16, 9478), (7, 584110036), (11, 301708744), (17, 131072746)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 7, 11, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10472, SeedThirteen.chiefBound5236, SeedThirteen.chiefBound2618, SeedThirteen.chiefBound1309, SeedFourteen.chiefBound2992, SeedFourteen.chiefBound1904, SeedThirteen.chiefBound1232, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21000 : ChiefCostBound 21000 58479764990759516 :=
  chiefCostBound_edges [(2, 124392560412500), (4, 530230420740), (8, 8439046716), (3, 66563027309918), (5, 76222936616), (25, 10761756), (125, 26004), (7, 1925953743722)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 5, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10500, SeedThirteen.chiefBound5250, SeedThirteen.chiefBound2625, SeedThirteen.chiefBound7000, SeedThirteen.chiefBound4200, SeedThirteen.chiefBound840, SeedThirteen.chiefBound168, SeedThirteen.chiefBound3000, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21060 : ChiefCostBound 21060 983646594821140 :=
  chiefCostBound_edges [(2, 2827363575204), (4, 35508318012), (3, 32698614814), (9, 28330006), (27, 185954), (81, 3494), (5, 119659162584), (13, 88491406544)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 5, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10530, SeedThirteen.chiefBound5265, SeedThirteen.chiefBound7020, SeedThirteen.chiefBound2340, SeedThirteen.chiefBound780, SeedThirteen.chiefBound260, SeedThirteen.chiefBound4212, SeedThirteen.chiefBound1620, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21120 : ChiefCostBound 21120 3383063815259649559654693392 :=
  chiefCostBound_edges [(2, 123538767171706765328), (4, 261243985502992), (8, 18789161104), (16, 17548752), (32, 152912), (64, 3120), (128, 208), (3, 2285257557752932184478832), (5, 257918356632780101245060), (11, 135877865356649307593020)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10560, SeedThirteen.chiefBound5280, SeedThirteen.chiefBound2640, SeedThirteen.chiefBound1320, SeedThirteen.chiefBound660, SeedThirteen.chiefBound330, SeedThirteen.chiefBound165, SeedThirteen.chiefBound7040, SeedThirteen.chiefBound4224, SeedFourteen.chiefBound1920, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21168 : ChiefCostBound 21168 101024813675170015 :=
  chiefCostBound_edges [(2, 27960862976007), (4, 72345197689), (8, 446054515), (16, 9460253), (3, 24792963284152), (9, 49162977043), (27, 234153010), (7, 2974796508832), (49, 3461620856)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10584, SeedThirteen.chiefBound5292, SeedThirteen.chiefBound2646, SeedThirteen.chiefBound1323, SeedThirteen.chiefBound7056, SeedThirteen.chiefBound2352, SeedThirteen.chiefBound784, SeedThirteen.chiefBound3024, SeedThirteen.chiefBound432, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21240 : ChiefCostBound 21240 92305422558 :=
  chiefCostBound_edges [(2, 513176906), (4, 1608030), (8, 80578), (3, 243189120), (9, 2517904), (5, 9709225), (59, 2244265)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 5, 59] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10620, SeedFourteen.chiefBound5310, SeedFourteen.chiefBound2655, SeedThirteen.chiefBound7080, SeedThirteen.chiefBound2360, ordinaryChiefBound4248, SeedThirteen.chiefBound360, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21252 : ChiefCostBound 21252 6575367280 :=
  chiefCostBound_edges [(2, 18374320), (4, 592720), (3, 48356810), (7, 685082), (11, 486734), (23, 190250)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 7, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10626, SeedThirteen.chiefBound5313, ordinaryChiefBound7084, SeedThirteen.chiefBound3036, SeedThirteen.chiefBound1932, SeedThirteen.chiefBound924, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21384 : ChiefCostBound 21384 60188958497841114706 :=
  chiefCostBound_edges [(2, 88077859223821766), (4, 330128479402574), (8, 4425132070946), (3, 39959315486458), (9, 2095266112), (27, 2819977), (81, 30308), (243, 771), (11, 15890346916128786)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 3, 3, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10692, SeedThirteen.chiefBound5346, SeedThirteen.chiefBound2673, SeedThirteen.chiefBound7128, SeedThirteen.chiefBound2376, SeedThirteen.chiefBound792, SeedThirteen.chiefBound264, SeedThirteen.chiefBound88, SeedThirteen.chiefBound1944, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21420 : ChiefCostBound 21420 601834326844 :=
  chiefCostBound_edges [(2, 1705841092), (4, 35744572), (3, 1178162032), (9, 8152562), (5, 53049274), (7, 42041822), (17, 13935202)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 7, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10710, SeedThirteen.chiefBound5355, SeedThirteen.chiefBound7140, SeedThirteen.chiefBound2380, SeedThirteen.chiefBound4284, SeedThirteen.chiefBound3060, SeedThirteen.chiefBound1260, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21560 : ChiefCostBound 21560 29004377646414 :=
  chiefCostBound_edges [(2, 114870289370), (4, 467892542), (8, 15117282), (5, 2011454857), (7, 379279182), (49, 163648), (11, 564380887)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 7, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10780, SeedFourteen.chiefBound5390, SeedFourteen.chiefBound2695, SeedThirteen.chiefBound4312, SeedThirteen.chiefBound3080, SeedThirteen.chiefBound440, SeedThirteen.chiefBound1960, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21600 : ChiefCostBound 21600 1907943911648819181189 :=
  chiefCostBound_edges [(2, 39460013388745157), (4, 11867483033565), (8, 30343931459), (16, 214554169), (32, 4405943), (3, 229588483346713758), (9, 225559200909027), (27, 496919599754), (5, 64895040140928624), (25, 40944664367256)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 3, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10800, SeedThirteen.chiefBound5400, SeedThirteen.chiefBound2700, SeedThirteen.chiefBound1350, SeedThirteen.chiefBound675, SeedThirteen.chiefBound7200, SeedThirteen.chiefBound2400, SeedThirteen.chiefBound800, SeedThirteen.chiefBound4320, SeedThirteen.chiefBound864, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21660 : ChiefCostBound 21660 85983491078 :=
  chiefCostBound_edges [(2, 215386210), (4, 6950398), (3, 634987617), (5, 8947765), (19, 305384), (361, 460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 19, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10830, SeedThirteen.chiefBound5415, SeedThirteen.chiefBound7220, SeedThirteen.chiefBound4332, SeedThirteen.chiefBound1140, SeedThirteen.chiefBound60, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21780 : ChiefCostBound 21780 2634500594356 :=
  chiefCostBound_edges [(2, 7841540724), (4, 161932524), (3, 5337444278), (9, 37161929), (5, 249581852), (11, 22770026), (121, 22259)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 11, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10890, SeedThirteen.chiefBound5445, SeedThirteen.chiefBound7260, SeedThirteen.chiefBound2420, SeedThirteen.chiefBound4356, SeedThirteen.chiefBound1980, SeedThirteen.chiefBound180, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21840 : ChiefCostBound 21840 495752481628560 :=
  chiefCostBound_edges [(2, 157720026576), (4, 648666960), (8, 4228400), (16, 136400), (3, 960335745918), (5, 34163926596), (7, 24814880638), (13, 10047531004)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 5, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10920, SeedThirteen.chiefBound5460, SeedThirteen.chiefBound2730, SeedThirteen.chiefBound1365, SeedThirteen.chiefBound7280, SeedThirteen.chiefBound4368, SeedThirteen.chiefBound3120, SeedThirteen.chiefBound1680, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21888 : ChiefCostBound 21888 676855866627641718590386369 :=
  chiefCostBound_edges [(2, 24827562299571580609), (4, 51367262165441), (8, 3908654209), (16, 3686265), (32, 36567), (64, 781), (128, 67), (3, 582396032765271945063652), (9, 1063762803278804311315), (19, 83976502993108997255460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 3, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10944, SeedThirteen.chiefBound5472, SeedThirteen.chiefBound2736, SeedThirteen.chiefBound1368, SeedThirteen.chiefBound684, SeedThirteen.chiefBound342, SeedThirteen.chiefBound171, SeedThirteen.chiefBound7296, SeedThirteen.chiefBound2432, SeedFourteen.chiefBound1152, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound21924 : ChiefCostBound 21924 165364594642 :=
  chiefCostBound_edges [(2, 469750698), (4, 11540790), (3, 138148882), (9, 689948), (27, 13964), (7, 20433680), (29, 9409920)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 7, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound10962, SeedFourteen.chiefBound5481, ordinaryChiefBound7308, SeedFourteen.chiefBound2436, SeedFourteen.chiefBound812, SeedFourteen.chiefBound3132, SeedThirteen.chiefBound756, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22000 : ChiefCostBound 22000 824446031575379906 :=
  chiefCostBound_edges [(2, 242608961327538), (4, 979147010430), (8, 5682487202), (16, 184165886), (5, 822016156831), (25, 90887056), (125, 177899), (11, 6011578314464)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5, 5, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11000, SeedThirteen.chiefBound5500, SeedThirteen.chiefBound2750, SeedThirteen.chiefBound1375, SeedThirteen.chiefBound4400, SeedThirteen.chiefBound880, SeedThirteen.chiefBound176, SeedThirteen.chiefBound2000, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22032 : ChiefCostBound 22032 176249240777234804 :=
  chiefCostBound_edges [(2, 48391873946836), (4, 140177200508), (8, 876576044), (16, 22725620), (3, 4920700255952), (9, 3513210137), (27, 19636396), (81, 261521), (17, 46337611367390)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 3, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11016, SeedThirteen.chiefBound5508, SeedThirteen.chiefBound2754, SeedThirteen.chiefBound1377, SeedThirteen.chiefBound7344, SeedThirteen.chiefBound2448, SeedThirteen.chiefBound816, SeedThirteen.chiefBound272, SeedThirteen.chiefBound1296, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
