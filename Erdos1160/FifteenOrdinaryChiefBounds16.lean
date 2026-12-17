module

public import Erdos1160.FifteenOrdinaryChiefBounds15

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound26520 : ChiefCostBound 26520 817791460976 :=
  chiefCostBound_edges [(2, 3241995520), (4, 11990800), (8, 386800), (3, 3002329398), (5, 66208218), (13, 31195506), (17, 21635502)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 13, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13260, SeedFourteen.chiefBound6630, SeedFourteen.chiefBound3315, SeedFourteen.chiefBound8840, SeedFourteen.chiefBound5304, SeedThirteen.chiefBound2040, SeedThirteen.chiefBound1560, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26676 : ChiefCostBound 26676 142154101850 :=
  chiefCostBound_edges [(2, 402499290), (4, 9769862), (3, 121931402), (9, 619520), (27, 12776), (13, 14605920), (19, 11762832)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13338, SeedThirteen.chiefBound6669, ordinaryChiefBound8892, SeedThirteen.chiefBound2964, SeedThirteen.chiefBound988, SeedThirteen.chiefBound2052, SeedThirteen.chiefBound1404, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26784 : ChiefCostBound 26784 242983631039880032 :=
  chiefCostBound_edges [(2, 9975834539872), (4, 3890152032), (8, 21762624), (16, 189136), (32, 9184), (3, 95910353863961), (9, 290910104564), (27, 2127463391), (31, 40944664367256)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 3, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound13392, ordinaryChiefBound6696, ordinaryChiefBound3348, SeedFourteen.chiefBound1674, SeedFourteen.chiefBound837, SeedFourteen.chiefBound8928, SeedThirteen.chiefBound2976, SeedThirteen.chiefBound992, SeedThirteen.chiefBound864, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26880 : ChiefCostBound 26880 4569809879097504159794977638156341244 :=
  chiefCostBound_edges [(2, 1411858495565898114928617468), (4, 55397670257749013500), (8, 131787905059324), (16, 10047531004), (32, 10761756), (64, 96980), (128, 2340), (256, 156), (3, 1410957673951162526198827763222436), (5, 260479823240861413204699574066260), (7, 206246260820402120990433666380348)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13440, SeedThirteen.chiefBound6720, SeedThirteen.chiefBound3360, SeedThirteen.chiefBound1680, SeedThirteen.chiefBound840, SeedThirteen.chiefBound420, SeedThirteen.chiefBound210, SeedThirteen.chiefBound105, ordinaryChiefBound8960, ordinaryChiefBound5376, ordinaryChiefBound3840, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound26928 : ChiefCostBound 26928 55904967370150 :=
  chiefCostBound_edges [(2, 16183305414), (4, 82611938), (8, 506430), (16, 22114), (3, 102295066540), (9, 584110036), (11, 3513210137), (17, 2527913105)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 11, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13464, SeedThirteen.chiefBound6732, SeedThirteen.chiefBound3366, SeedThirteen.chiefBound1683, SeedFourteen.chiefBound8976, SeedFourteen.chiefBound2992, SeedThirteen.chiefBound2448, SeedThirteen.chiefBound1584, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27000 : ChiefCostBound 27000 9521485739677542790 :=
  chiefCostBound_edges [(2, 12149483354091634), (4, 38420851581894), (8, 393328944218), (3, 1495350033715585), (9, 1925953743722), (27, 6079205408), (5, 11867483033565), (25, 1700324080), (125, 4499688)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 5, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13500, SeedThirteen.chiefBound6750, SeedThirteen.chiefBound3375, SeedFourteen.chiefBound9000, SeedThirteen.chiefBound3000, SeedThirteen.chiefBound1000, SeedThirteen.chiefBound5400, SeedThirteen.chiefBound1080, SeedThirteen.chiefBound216, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27040 : ChiefCostBound 27040 487143664994036693 :=
  chiefCostBound_edges [(2, 28989813973141), (4, 10850840653), (8, 85458591), (16, 657783), (32, 43945), (5, 24477109525818), (13, 905674224786), (169, 339259909)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 5, 13, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13520, SeedThirteen.chiefBound6760, SeedThirteen.chiefBound3380, SeedThirteen.chiefBound1690, SeedThirteen.chiefBound845, SeedThirteen.chiefBound5408, SeedThirteen.chiefBound2080, SeedThirteen.chiefBound160, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27060 : ChiefCostBound 27060 21397053072 :=
  chiefCostBound_edges [(2, 41864880), (4, 1350480), (3, 157721298), (5, 1658540), (11, 1003862), (41, 152912)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound13530, ordinaryChiefBound6765, ordinaryChiefBound9020, ordinaryChiefBound5412, ordinaryChiefBound2460, SeedThirteen.chiefBound660, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27072 : ChiefCostBound 27072 157402001825214501625 :=
  chiefCostBound_edges [(2, 189414662677497), (4, 13992598457), (8, 7606321), (16, 80471), (32, 977), (64, 95), (3, 234689059926551348), (9, 901132094501807), (47, 7144901150976164)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13536, SeedThirteen.chiefBound6768, SeedThirteen.chiefBound3384, SeedThirteen.chiefBound1692, SeedThirteen.chiefBound846, SeedThirteen.chiefBound423, SeedFourteen.chiefBound9024, SeedFourteen.chiefBound3008, SeedThirteen.chiefBound576, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27104 : ChiefCostBound 27104 271709217579225969 :=
  chiefCostBound_edges [(2, 16501723990193), (4, 6699073705), (8, 53332879), (16, 449201), (32, 30015), (7, 10984763751530), (11, 968728375146), (121, 412228295)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 7, 11, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13552, SeedThirteen.chiefBound6776, SeedThirteen.chiefBound3388, SeedThirteen.chiefBound1694, SeedThirteen.chiefBound847, SeedThirteen.chiefBound3872, SeedThirteen.chiefBound2464, SeedThirteen.chiefBound224, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27144 : ChiefCostBound 27144 48609655026 :=
  chiefCostBound_edges [(2, 268383622), (4, 932670), (8, 44706), (3, 140282214), (9, 1494154), (13, 4927705), (29, 3025977)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 13, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13572, SeedThirteen.chiefBound6786, SeedThirteen.chiefBound3393, ordinaryChiefBound9048, ordinaryChiefBound3016, SeedFourteen.chiefBound2088, SeedThirteen.chiefBound936, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27200 : ChiefCostBound 27200 36589957537747725433289 :=
  chiefCostBound_edges [(2, 48946111306003401), (4, 3020305477129), (8, 1681909153), (16, 13421843), (32, 149919), (64, 10017), (5, 488529777644330574), (25, 116994578668817), (17, 100450046338140810)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 5, 5, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13600, SeedFourteen.chiefBound6800, SeedFourteen.chiefBound3400, SeedFourteen.chiefBound1700, SeedThirteen.chiefBound850, SeedThirteen.chiefBound425, SeedFourteen.chiefBound5440, SeedFourteen.chiefBound1088, SeedThirteen.chiefBound1600, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27216 : ChiefCostBound 27216 335282339874867130821058 :=
  chiefCostBound_edges [(2, 53752693635426935442), (4, 75999857723974518), (8, 304446041029174), (16, 3873666133978), (3, 112310366601025294), (9, 2974796508832), (27, 2022234697), (81, 11000596), (243, 132391), (7, 48315194119631547410)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13608, SeedThirteen.chiefBound6804, SeedThirteen.chiefBound3402, SeedThirteen.chiefBound1701, SeedFourteen.chiefBound9072, SeedThirteen.chiefBound3024, SeedThirteen.chiefBound1008, SeedThirteen.chiefBound336, SeedThirteen.chiefBound112, SeedThirteen.chiefBound3888, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27300 : ChiefCostBound 27300 31616407469400 :=
  chiefCostBound_edges [(2, 78838711800), (4, 1251809800), (3, 75195314418), (5, 648666960), (25, 229484), (7, 1078941774), (13, 332197800)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 5, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13650, SeedThirteen.chiefBound6825, SeedFourteen.chiefBound9100, SeedThirteen.chiefBound5460, SeedThirteen.chiefBound1092, SeedThirteen.chiefBound3900, SeedThirteen.chiefBound2100, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27360 : ChiefCostBound 27360 706290485276716622 :=
  chiefCostBound_edges [(2, 26520638497838), (4, 10193971758), (8, 50316346), (16, 405630), (32, 17058), (3, 774913022338648), (9, 2092871293992), (5, 51367262165441), (19, 21950527809873)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13680, SeedThirteen.chiefBound6840, SeedThirteen.chiefBound3420, SeedThirteen.chiefBound1710, SeedThirteen.chiefBound855, SeedFourteen.chiefBound9120, SeedThirteen.chiefBound3040, SeedThirteen.chiefBound5472, SeedThirteen.chiefBound1440, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27456 : ChiefCostBound 27456 645280692394553786584 :=
  chiefCostBound_edges [(2, 948198412797400), (4, 62167070296), (8, 40234200), (16, 334952), (32, 4680), (64, 312), (3, 1024839198668205032), (11, 23765804896515868), (13, 19802036778429572)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13728, SeedThirteen.chiefBound6864, SeedThirteen.chiefBound3432, SeedThirteen.chiefBound1716, SeedThirteen.chiefBound858, SeedThirteen.chiefBound429, ordinaryChiefBound9152, SeedThirteen.chiefBound2496, SeedThirteen.chiefBound2112, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27540 : ChiefCostBound 27540 1503470707966280 :=
  chiefCostBound_edges [(2, 3776212860360), (4, 49949234584), (3, 48962313686), (9, 42041822), (27, 262190), (81, 5018), (5, 140177200508), (17, 88491406544)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 5, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13770, SeedFourteen.chiefBound6885, SeedFourteen.chiefBound9180, SeedThirteen.chiefBound3060, SeedThirteen.chiefBound1020, SeedThirteen.chiefBound340, SeedThirteen.chiefBound5508, SeedThirteen.chiefBound1620, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27552 : ChiefCostBound 27552 7244722459090864 :=
  chiefCostBound_edges [(2, 424548873520), (4, 153392496), (8, 1206320), (16, 9360), (32, 624), (3, 21970203376656), (7, 439726403244), (41, 68968532948)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 7, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13776, SeedThirteen.chiefBound6888, SeedThirteen.chiefBound3444, SeedThirteen.chiefBound1722, SeedThirteen.chiefBound861, ordinaryChiefBound9184, SeedFourteen.chiefBound3936, SeedThirteen.chiefBound672, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27600 : ChiefCostBound 27600 4161796282357528 :=
  chiefCostBound_edges [(2, 1038212277432), (4, 4139976344), (8, 20748360), (16, 669624), (3, 8192895527995), (5, 76600890508), (25, 26390740), (23, 17719409507)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 5, 5, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13800, SeedThirteen.chiefBound6900, SeedThirteen.chiefBound3450, SeedThirteen.chiefBound1725, ordinaryChiefBound9200, SeedThirteen.chiefBound5520, SeedThirteen.chiefBound1104, SeedThirteen.chiefBound1200, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27720 : ChiefCostBound 27720 86831947902716 :=
  chiefCostBound_edges [(2, 210781655956), (4, 813935812), (8, 16191292), (3, 110709163568), (9, 379279182), (5, 5928332154), (7, 4694837310), (11, 2874548454)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 5, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13860, SeedThirteen.chiefBound6930, SeedThirteen.chiefBound3465, SeedFourteen.chiefBound9240, SeedThirteen.chiefBound3080, SeedThirteen.chiefBound5544, SeedThirteen.chiefBound3960, SeedThirteen.chiefBound2520, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27840 : ChiefCostBound 27840 1649746211013991687694 :=
  chiefCostBound_edges [(2, 2101338156581518), (4, 129595956814), (8, 70967550), (16, 572114), (32, 6630), (64, 442), (3, 2483521210893573954), (5, 83550010274008028), (29, 11323105101106364)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 5, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13920, SeedThirteen.chiefBound6960, SeedThirteen.chiefBound3480, SeedThirteen.chiefBound1740, SeedThirteen.chiefBound870, SeedThirteen.chiefBound435, SeedFourteen.chiefBound9280, ordinaryChiefBound5568, SeedThirteen.chiefBound960, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27864 : ChiefCostBound 27864 106831212472794 :=
  chiefCostBound_edges [(2, 379588794774), (4, 1339104370), (8, 43735102), (3, 5320372800), (9, 6961737), (27, 64740), (81, 1827), (43, 30226266750)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 3, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound13932, ordinaryChiefBound6966, ordinaryChiefBound3483, SeedFourteen.chiefBound9288, SeedFourteen.chiefBound3096, SeedFourteen.chiefBound1032, SeedFourteen.chiefBound344, SeedThirteen.chiefBound648, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound27888 : ChiefCostBound 27888 2797767424846 :=
  chiefCostBound_edges [(2, 545632638), (4, 4168034), (8, 17550), (16, 1170), (3, 16633181506), (7, 158814820), (83, 11000596)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 7, 83] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound13944, SeedThirteen.chiefBound6972, SeedThirteen.chiefBound3486, SeedThirteen.chiefBound1743, ordinaryChiefBound9296, ordinaryChiefBound3984, SeedThirteen.chiefBound336, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28000 : ChiefCostBound 28000 5061970261584797287886 :=
  chiefCostBound_edges [(2, 173246010355241294), (4, 66563027309918), (8, 278612791298), (16, 2167377174), (32, 70491882), (5, 3789299444116011), (25, 304402797156), (125, 412228295), (7, 80763439707236704)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 5, 5, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14000, SeedThirteen.chiefBound7000, SeedThirteen.chiefBound3500, SeedThirteen.chiefBound1750, SeedThirteen.chiefBound875, SeedThirteen.chiefBound5600, SeedThirteen.chiefBound1120, SeedThirteen.chiefBound224, SeedThirteen.chiefBound4000, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
