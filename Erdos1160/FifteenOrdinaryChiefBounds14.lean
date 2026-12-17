module

public import Erdos1160.FifteenOrdinaryChiefBounds13

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound23712 : ChiefCostBound 23712 2717656645639456 :=
  chiefCostBound_edges [(2, 168047206560), (4, 76505184), (8, 619520), (16, 6240), (32, 416), (3, 8416811580704), (13, 156077399012), (19, 106557486044)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11856, SeedThirteen.chiefBound5928, SeedThirteen.chiefBound2964, SeedThirteen.chiefBound1482, SeedThirteen.chiefBound741, ordinaryChiefBound7904, SeedThirteen.chiefBound1824, SeedThirteen.chiefBound1248, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23760 : ChiefCostBound 23760 38198811333680494 :=
  chiefCostBound_edges [(2, 10043431740894), (4, 26197471994), (8, 150814842), (16, 3254758), (3, 9477004351102), (9, 18789161104), (27, 90887056), (5, 3619714217792), (11, 2709145492592)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11880, SeedThirteen.chiefBound5940, SeedThirteen.chiefBound2970, SeedThirteen.chiefBound1485, SeedThirteen.chiefBound7920, SeedThirteen.chiefBound2640, SeedThirteen.chiefBound880, SeedThirteen.chiefBound4752, SeedThirteen.chiefBound2160, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23800 : ChiefCostBound 23800 46878944755038 :=
  chiefCostBound_edges [(2, 182216944202), (4, 621188190), (8, 20051906), (5, 1030010718), (25, 380536), (7, 1681909153), (17, 245833843)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 5, 7, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11900, SeedThirteen.chiefBound5950, SeedThirteen.chiefBound2975, SeedThirteen.chiefBound4760, SeedThirteen.chiefBound952, SeedFourteen.chiefBound3400, SeedThirteen.chiefBound1400, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23808 : ChiefCostBound 23808 4024178090295060001818167977858420 :=
  chiefCostBound_edges [(2, 1580838453773661309250420), (4, 95323941872293492), (8, 290910104564), (16, 37231540), (32, 51828), (64, 876), (128, 28), (256, 4), (3, 3983735830581453452283208621599), (31, 110217270794283457135290419715)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11904, SeedThirteen.chiefBound5952, SeedThirteen.chiefBound2976, SeedThirteen.chiefBound1488, SeedThirteen.chiefBound744, SeedThirteen.chiefBound372, SeedThirteen.chiefBound186, SeedThirteen.chiefBound93, ordinaryChiefBound7936, SeedFourteen.chiefBound768, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23868 : ChiefCostBound 23868 118065322438 :=
  chiefCostBound_edges [(2, 363490074), (4, 8711430), (3, 101731054), (9, 539174), (27, 11042), (13, 13603760), (17, 11762832)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 13, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11934, SeedFourteen.chiefBound5967, SeedThirteen.chiefBound7956, SeedThirteen.chiefBound2652, SeedThirteen.chiefBound884, SeedThirteen.chiefBound1836, SeedThirteen.chiefBound1404, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23940 : ChiefCostBound 23940 812677178292 :=
  chiefCostBound_edges [(2, 2102740228), (4, 44755708), (3, 1531306560), (9, 10663658), (5, 63539582), (7, 50316346), (19, 13935202)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 7, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11970, SeedFourteen.chiefBound5985, SeedThirteen.chiefBound7980, SeedThirteen.chiefBound2660, ordinaryChiefBound4788, SeedThirteen.chiefBound3420, SeedThirteen.chiefBound1260, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24000 : ChiefCostBound 24000 83036724145455512871346234 :=
  chiefCostBound_edges [(2, 97715617479677894202), (4, 3701183400023482), (8, 1925953743722), (16, 8574806630), (32, 97508778), (64, 3167254), (3, 35345510451744446424160), (5, 90475078616726242659), (25, 11323105101106364), (125, 25484056416899)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 5, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12000, SeedThirteen.chiefBound6000, SeedThirteen.chiefBound3000, SeedThirteen.chiefBound1500, SeedThirteen.chiefBound750, SeedThirteen.chiefBound375, SeedThirteen.chiefBound8000, SeedThirteen.chiefBound4800, SeedThirteen.chiefBound960, SeedThirteen.chiefBound192, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24024 : ChiefCostBound 24024 465012703920 :=
  chiefCostBound_edges [(2, 1868464320), (4, 8231120), (8, 265520), (3, 1693824750), (7, 40234200), (11, 27015588), (13, 22124886)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 7, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12012, SeedThirteen.chiefBound6006, SeedThirteen.chiefBound3003, SeedThirteen.chiefBound8008, SeedThirteen.chiefBound3432, SeedThirteen.chiefBound2184, SeedThirteen.chiefBound1848, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24108 : ChiefCostBound 24108 55028302682 :=
  chiefCostBound_edges [(2, 122570470), (4, 3954490), (3, 402776481), (7, 1206320), (49, 1036), (41, 435157)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 7, 7, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12054, SeedFourteen.chiefBound6027, ordinaryChiefBound8036, SeedThirteen.chiefBound3444, SeedThirteen.chiefBound492, SeedThirteen.chiefBound588, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24192 : ChiefCostBound 24192 2645590784127200030556168196768 :=
  chiefCostBound_edges [(2, 55152498469237904626336), (4, 71623036907233952), (8, 2974796508832), (16, 1824611232), (32, 9409920), (64, 140368), (128, 5920), (3, 235470292758703813726112137), (9, 167544013391247811423828), (27, 251043000411257457415), (7, 360810140634067577245501272)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12096, SeedThirteen.chiefBound6048, SeedThirteen.chiefBound3024, SeedThirteen.chiefBound1512, SeedThirteen.chiefBound756, SeedThirteen.chiefBound378, SeedThirteen.chiefBound189, ordinaryChiefBound8064, SeedFourteen.chiefBound2688, SeedThirteen.chiefBound896, SeedFourteen.chiefBound3456, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24200 : ChiefCostBound 24200 200321719738024 :=
  chiefCostBound_edges [(2, 785757977664), (4, 2759501912), (8, 89277112), (5, 4643869099), (25, 1828234), (11, 603397063), (121, 177658)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 5, 11, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12100, SeedThirteen.chiefBound6050, SeedThirteen.chiefBound3025, SeedThirteen.chiefBound4840, SeedThirteen.chiefBound968, SeedThirteen.chiefBound2200, SeedThirteen.chiefBound200, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24288 : ChiefCostBound 24288 3155426214056950 :=
  chiefCostBound_edges [(2, 193399230646), (4, 85019430), (8, 685082), (16, 6630), (32, 442), (3, 9742767223194), (11, 195718985364), (23, 92702172804)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12144, SeedThirteen.chiefBound6072, SeedThirteen.chiefBound3036, SeedThirteen.chiefBound1518, SeedThirteen.chiefBound759, ordinaryChiefBound8096, SeedThirteen.chiefBound2208, SeedThirteen.chiefBound1056, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24300 : ChiefCostBound 24300 2146823970863208974558 :=
  chiefCostBound_edges [(2, 4127538469006536202), (4, 25848480761904710), (3, 906041217384674), (9, 30343931459), (27, 26388434), (81, 186005), (243, 3318), (5, 70944560633320838), (25, 43771610976750)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 3, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12150, SeedThirteen.chiefBound6075, SeedThirteen.chiefBound8100, SeedThirteen.chiefBound2700, SeedThirteen.chiefBound900, SeedThirteen.chiefBound300, SeedThirteen.chiefBound100, SeedThirteen.chiefBound4860, SeedThirteen.chiefBound972, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24360 : ChiefCostBound 24360 1126896928976 :=
  chiefCostBound_edges [(2, 4415561680), (4, 15695920), (8, 506320), (3, 4087899822), (5, 85995060), (7, 70967550), (29, 10761756)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 7, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12180, SeedThirteen.chiefBound6090, SeedThirteen.chiefBound3045, ordinaryChiefBound8120, ordinaryChiefBound4872, SeedThirteen.chiefBound3480, SeedThirteen.chiefBound840, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24480 : ChiefCostBound 24480 554840757027215242 :=
  chiefCostBound_edges [(2, 20932708095754), (4, 8565901434), (8, 42041822), (16, 363150), (32, 15058), (3, 608388435581794), (9, 1619165309646), (5, 45791605852377), (17, 21950527809873)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 5, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12240, SeedThirteen.chiefBound6120, SeedThirteen.chiefBound3060, SeedThirteen.chiefBound1530, SeedThirteen.chiefBound765, SeedThirteen.chiefBound8160, SeedThirteen.chiefBound2720, SeedThirteen.chiefBound4896, SeedThirteen.chiefBound1440, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24624 : ChiefCostBound 24624 194631822365409250 :=
  chiefCostBound_edges [(2, 51578716553010), (4, 151816358430), (8, 907431226), (16, 24026806), (3, 5456543537536), (9, 3908654209), (27, 21756772), (81, 293491), (19, 46337611367390)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 3, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12312, SeedThirteen.chiefBound6156, SeedThirteen.chiefBound3078, SeedThirteen.chiefBound1539, ordinaryChiefBound8208, SeedThirteen.chiefBound2736, SeedThirteen.chiefBound912, SeedThirteen.chiefBound304, SeedThirteen.chiefBound1296, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24640 : ChiefCostBound 24640 6172793794943933888382 :=
  chiefCostBound_edges [(2, 9271162780043134), (4, 596870793470), (8, 379279182), (16, 3097322), (32, 40290), (64, 2686), (5, 264254027259783530), (7, 160425773633932272), (11, 65367355130286884)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 5, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12320, SeedThirteen.chiefBound6160, SeedThirteen.chiefBound3080, SeedThirteen.chiefBound1540, SeedThirteen.chiefBound770, SeedThirteen.chiefBound385, SeedThirteen.chiefBound4928, SeedThirteen.chiefBound3520, SeedThirteen.chiefBound2240, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24696 : ChiefCostBound 24696 23217558123973523 :=
  chiefCostBound_edges [(2, 56033766379173), (4, 241866024299), (8, 4723824517), (3, 30096499664090), (9, 102299244826), (7, 13038959544), (49, 2429121), (343, 16980)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 7, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12348, SeedThirteen.chiefBound6174, SeedThirteen.chiefBound3087, SeedFourteen.chiefBound8232, SeedThirteen.chiefBound2744, SeedThirteen.chiefBound3528, SeedThirteen.chiefBound504, SeedThirteen.chiefBound72, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24800 : ChiefCostBound 24800 406338533562144771 :=
  chiefCostBound_edges [(2, 23162728590851), (4, 8153359243), (8, 62466685), (16, 428267), (32, 28581), (5, 7059068828556), (25, 2127463391), (31, 496919599754)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 5, 5, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound12400, ordinaryChiefBound6200, SeedFourteen.chiefBound3100, SeedThirteen.chiefBound1550, SeedThirteen.chiefBound775, SeedThirteen.chiefBound4960, SeedThirteen.chiefBound992, SeedThirteen.chiefBound800, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24864 : ChiefCostBound 24864 5530560872876572 :=
  chiefCostBound_edges [(2, 327646573596), (4, 128720700), (8, 1017908), (16, 8580), (32, 572), (3, 16669263423812), (7, 376222897148), (37, 68968532948)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 7, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12432, SeedFourteen.chiefBound6216, SeedFourteen.chiefBound3108, SeedFourteen.chiefBound1554, SeedFourteen.chiefBound777, SeedFourteen.chiefBound8288, ordinaryChiefBound3552, SeedThirteen.chiefBound672, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24948 : ChiefCostBound 24948 990772753804444 :=
  chiefCostBound_edges [(2, 2814632077500), (4, 35246838564), (3, 33117442390), (9, 28900078), (27, 190250), (81, 3614), (7, 110696511734), (11, 95154519138)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12474, SeedFourteen.chiefBound6237, SeedFourteen.chiefBound8316, SeedThirteen.chiefBound2772, SeedThirteen.chiefBound924, SeedThirteen.chiefBound308, SeedThirteen.chiefBound3564, SeedThirteen.chiefBound2268, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound24960 : ChiefCostBound 24960 5055023142217871078938538046 :=
  chiefCostBound_edges [(2, 178311480894191030590), (4, 354059004385726), (8, 24814880638), (16, 21635502), (32, 185954), (64, 3510), (128, 234), (3, 3551409684271062548898962), (5, 319166609051148611202460), (13, 135877865356649307593020)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 5, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12480, SeedThirteen.chiefBound6240, SeedThirteen.chiefBound3120, SeedThirteen.chiefBound1560, SeedThirteen.chiefBound780, SeedThirteen.chiefBound390, SeedThirteen.chiefBound195, SeedFourteen.chiefBound8320, SeedFourteen.chiefBound4992, SeedFourteen.chiefBound1920, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25080 : ChiefCostBound 25080 774023490416 :=
  chiefCostBound_edges [(2, 3068952160), (4, 11693200), (8, 377200), (3, 2830215198), (5, 64914882), (11, 36668760), (19, 17548752)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 11, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound12540, SeedFourteen.chiefBound6270, SeedFourteen.chiefBound3135, SeedFourteen.chiefBound8360, ordinaryChiefBound5016, SeedThirteen.chiefBound2280, SeedThirteen.chiefBound1320, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound25088 : ChiefCostBound 25088 3885675678999396605979975564566658944331885970 :=
  chiefCostBound_edges [(2, 8971085307273368533565440400202642), (4, 5075970430004322927088274), (8, 373047296860282386), (16, 1614863552466), (32, 234153010), (64, 453266), (128, 8054), (256, 346), (512, 50), (7, 38867459076745525165513929222759043574791), (49, 17900250981552788648560562897971839489)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound12544, ordinaryChiefBound6272, SeedFourteen.chiefBound3136, SeedThirteen.chiefBound1568, SeedThirteen.chiefBound784, SeedThirteen.chiefBound392, SeedThirteen.chiefBound196, SeedThirteen.chiefBound98, SeedThirteen.chiefBound49, ordinaryChiefBound3584, ordinaryChiefBound512, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
