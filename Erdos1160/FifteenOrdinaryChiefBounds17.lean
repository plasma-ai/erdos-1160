module

public import Erdos1160.FifteenOrdinaryChiefBounds16

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound28080 : ChiefCostBound 28080 49946797399260626 :=
  chiefCostBound_edges [(2, 12423490159170), (4, 32698614814), (8, 175376394), (16, 3846294), (3, 12527431117394), (9, 24814880638), (27, 122758930), (5, 4005590281648), (13, 2709145492592)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 5, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14040, SeedThirteen.chiefBound7020, SeedThirteen.chiefBound3510, SeedThirteen.chiefBound1755, SeedFourteen.chiefBound9360, SeedThirteen.chiefBound3120, SeedThirteen.chiefBound1040, SeedThirteen.chiefBound5616, SeedThirteen.chiefBound2160, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28160 : ChiefCostBound 28160 1959472690499621491197934163092012968494843760 :=
  chiefCostBound_edges [(2, 4297714773376620094837282891015536), (4, 2285257557752932184478832), (8, 160425773633932272), (16, 650444189616), (32, 90887056), (64, 163648), (128, 2840), (256, 112), (512, 16), (5, 76888384917924651773323750805196488590347), (11, 28053692106132940794245456922837023727621)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound14080, SeedThirteen.chiefBound7040, SeedThirteen.chiefBound3520, SeedThirteen.chiefBound1760, SeedThirteen.chiefBound880, SeedThirteen.chiefBound440, SeedThirteen.chiefBound220, SeedThirteen.chiefBound110, SeedThirteen.chiefBound55, ordinaryChiefBound5632, ordinaryChiefBound2560, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28224 : ChiefCostBound 28224 535838268920065623757880 :=
  chiefCostBound_edges [(2, 630887695802858296), (4, 24792963284152), (8, 13038959544), (16, 63244456), (32, 735256), (64, 28664), (3, 295130142947889976595), (9, 373047296860282386), (7, 9703702847914527625), (49, 7144901150976164)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14112, SeedThirteen.chiefBound7056, SeedThirteen.chiefBound3528, SeedThirteen.chiefBound1764, SeedThirteen.chiefBound882, SeedThirteen.chiefBound441, SeedFourteen.chiefBound9408, SeedFourteen.chiefBound3136, SeedFourteen.chiefBound4032, SeedThirteen.chiefBound576, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28320 : ChiefCostBound 28320 13648977146744128 :=
  chiefCostBound_edges [(2, 773389223104), (4, 243189120), (8, 1879904), (16, 12480), (32, 832), (3, 40374625247232), (5, 791112459972), (59, 59090206332)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 5, 59] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14160, SeedThirteen.chiefBound7080, SeedThirteen.chiefBound3540, SeedThirteen.chiefBound1770, SeedThirteen.chiefBound885, ordinaryChiefBound9440, ordinaryChiefBound5664, SeedThirteen.chiefBound480, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28380 : ChiefCostBound 28380 24326068000 :=
  chiefCostBound_edges [(2, 45560080), (4, 1469680), (3, 179514602), (5, 1793942), (11, 1087664), (43, 152912)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 11, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound14190, ordinaryChiefBound7095, SeedFourteen.chiefBound9460, SeedThirteen.chiefBound5676, ordinaryChiefBound2580, SeedThirteen.chiefBound660, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28392 : ChiefCostBound 28392 4136109019512 :=
  chiefCostBound_edges [(2, 16525373912), (4, 64788360), (8, 2091128), (3, 15222590587), (7, 312673035), (13, 27015588), (169, 26004)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 7, 13, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14196, SeedThirteen.chiefBound7098, SeedThirteen.chiefBound3549, SeedFourteen.chiefBound9464, SeedThirteen.chiefBound4056, SeedThirteen.chiefBound2184, SeedThirteen.chiefBound168, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28500 : ChiefCostBound 28500 2513202977881424 :=
  chiefCostBound_edges [(2, 5520960208080), (4, 87696781872), (3, 5982044933078), (5, 2583189324), (25, 305384), (125, 684), (19, 8574806630)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 5, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound14250, ordinaryChiefBound7125, SeedFourteen.chiefBound9500, SeedThirteen.chiefBound5700, SeedThirteen.chiefBound1140, SeedThirteen.chiefBound228, SeedThirteen.chiefBound1500, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28512 : ChiefCostBound 28512 6255689527427162259498 :=
  chiefCostBound_edges [(2, 133011252711116906), (4, 39959315486458), (8, 110696511734), (16, 788734418), (32, 19136990), (3, 87930953146911552), (9, 31908506359761), (27, 92702172804), (81, 590457931), (11, 1090923064477116222)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 3, 3, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14256, SeedThirteen.chiefBound7128, SeedThirteen.chiefBound3564, SeedThirteen.chiefBound1782, SeedThirteen.chiefBound891, SeedFourteen.chiefBound9504, SeedThirteen.chiefBound3168, SeedThirteen.chiefBound1056, SeedThirteen.chiefBound352, SeedThirteen.chiefBound2592, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28560 : ChiefCostBound 28560 1097264886670480 :=
  chiefCostBound_edges [(2, 291650191760), (4, 1178162032), (8, 6381040), (16, 205840), (3, 2192553523118), (5, 56295371416), (7, 40814674594), (17, 10047531004)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 5, 7, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14280, SeedThirteen.chiefBound7140, SeedThirteen.chiefBound3570, SeedThirteen.chiefBound1785, SeedFourteen.chiefBound9520, ordinaryChiefBound5712, SeedThirteen.chiefBound4080, SeedThirteen.chiefBound1680, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28620 : ChiefCostBound 28620 505100071694 :=
  chiefCostBound_edges [(2, 968332074), (4, 25437814), (3, 398252966), (9, 1557434), (27, 31694), (5, 39975632), (53, 8734544)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 5, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14310, SeedFourteen.chiefBound7155, ordinaryChiefBound9540, ordinaryChiefBound3180, SeedFourteen.chiefBound1060, SeedThirteen.chiefBound5724, SeedThirteen.chiefBound540, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28704 : ChiefCostBound 28704 4172806462589908 :=
  chiefCostBound_edges [(2, 253154851540), (4, 99557556), (8, 798620), (16, 7020), (32, 468), (3, 13146638476236), (13, 195718985364), (23, 106557486044)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 13, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14352, SeedThirteen.chiefBound7176, SeedThirteen.chiefBound3588, SeedThirteen.chiefBound1794, SeedThirteen.chiefBound897, SeedFourteen.chiefBound9568, SeedThirteen.chiefBound2208, SeedThirteen.chiefBound1248, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28800 : ChiefCostBound 28800 8793190449599861617440946234462 :=
  chiefCostBound_edges [(2, 180794936322891659921886), (4, 229588483346713758), (8, 9266378411390), (16, 5422834110), (32, 26388434), (64, 359698), (128, 13598), (3, 2235918900605425351652256355), (9, 1253202221502763795821194), (5, 200568238639883612974029137), (25, 83976502993108997255460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14400, SeedThirteen.chiefBound7200, SeedThirteen.chiefBound3600, SeedThirteen.chiefBound1800, SeedThirteen.chiefBound900, SeedThirteen.chiefBound450, SeedThirteen.chiefBound225, SeedFourteen.chiefBound9600, SeedFourteen.chiefBound3200, ordinaryChiefBound5760, SeedFourteen.chiefBound1152, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28860 : ChiefCostBound 28860 21610931040 :=
  chiefCostBound_edges [(2, 40907600), (4, 1319600), (3, 160169858), (5, 1618754), (13, 846410), (37, 185954)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound14430, ordinaryChiefBound7215, ordinaryChiefBound9620, ordinaryChiefBound5772, SeedFourteen.chiefBound2220, SeedThirteen.chiefBound780, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound28980 : ChiefCostBound 28980 1398483062980 :=
  chiefCostBound_edges [(2, 3064308388), (4, 67110748), (3, 2443709920), (9, 17186378), (5, 88694854), (7, 70009346), (23, 13935202)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 7, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14490, SeedFourteen.chiefBound7245, SeedFourteen.chiefBound9660, SeedThirteen.chiefBound3220, SeedFourteen.chiefBound5796, SeedFourteen.chiefBound4140, SeedThirteen.chiefBound1260, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29016 : ChiefCostBound 29016 55290772134 :=
  chiefCostBound_edges [(2, 308083298), (4, 1003950), (8, 48626), (3, 155496060), (9, 1660948), (13, 5197137), (31, 3025977)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 13, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound14508, ordinaryChiefBound7254, ordinaryChiefBound3627, SeedFourteen.chiefBound9672, SeedFourteen.chiefBound3224, SeedFourteen.chiefBound2232, SeedThirteen.chiefBound936, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29040 : ChiefCostBound 29040 4775630153324194 :=
  chiefCostBound_edges [(2, 1309657821858), (4, 5337444278), (8, 30182610), (16, 974478), (3, 9662480419555), (5, 260107511459), (11, 18789161104), (121, 9666652)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 5, 11, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14520, SeedThirteen.chiefBound7260, SeedThirteen.chiefBound3630, SeedThirteen.chiefBound1815, SeedFourteen.chiefBound9680, SeedThirteen.chiefBound5808, SeedThirteen.chiefBound2640, SeedThirteen.chiefBound240, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29120 : ChiefCostBound 29120 11293575062606299795902 :=
  chiefCostBound_edges [(2, 15285284089337662), (4, 960335745918), (8, 547134318), (16, 4412978), (32, 51150), (64, 3410), (5, 398110855474564764), (7, 239498402653025426), (13, 65367355130286884)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 5, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14560, SeedThirteen.chiefBound7280, SeedThirteen.chiefBound3640, SeedThirteen.chiefBound1820, SeedThirteen.chiefBound910, SeedThirteen.chiefBound455, SeedThirteen.chiefBound5824, SeedThirteen.chiefBound4160, SeedThirteen.chiefBound2240, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29160 : ChiefCostBound 29160 18778944937477163484733469962 :=
  chiefCostBound_edges [(2, 13644645530820639148979486), (4, 29103818286038200478270), (8, 198407088653824848578), (3, 50917843754436234922), (9, 33100243652752), (27, 1700324080), (81, 2244265), (243, 23852), (729, 573), (5, 1989289065579191883209766)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 3, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14580, SeedThirteen.chiefBound7290, SeedThirteen.chiefBound3645, SeedFourteen.chiefBound9720, SeedThirteen.chiefBound3240, SeedThirteen.chiefBound1080, SeedThirteen.chiefBound360, SeedThirteen.chiefBound120, SeedThirteen.chiefBound40, SeedThirteen.chiefBound5832, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29184 : ChiefCostBound 29184 556098818015371103590512668058477693837816036 :=
  chiefCostBound_edges [(2, 1157608006650956738922525205879012), (4, 582396032765271945063652), (8, 39808353741575908), (16, 156077399012), (32, 21756772), (64, 38916), (128, 684), (256, 28), (512, 4), (3, 270190146192283024336343366952571178873875), (19, 20849971436190583168354399523057858515971)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14592, SeedThirteen.chiefBound7296, SeedThirteen.chiefBound3648, SeedThirteen.chiefBound1824, SeedThirteen.chiefBound912, SeedThirteen.chiefBound456, SeedThirteen.chiefBound228, SeedThirteen.chiefBound114, SeedThirteen.chiefBound57, ordinaryChiefBound9728, ordinaryChiefBound1536, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29376 : ChiefCostBound 29376 105968653081972718773456 :=
  chiefCostBound_edges [(2, 120473094421397712), (4, 4920700255952), (8, 2556449872), (16, 13603760), (32, 160688), (64, 7280), (3, 21235978822849540825), (9, 33716186819955788), (27, 116994578668817), (17, 15300428566259006168)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 3, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14688, SeedThirteen.chiefBound7344, SeedThirteen.chiefBound3672, SeedThirteen.chiefBound1836, SeedThirteen.chiefBound918, SeedThirteen.chiefBound459, SeedFourteen.chiefBound9792, SeedFourteen.chiefBound3264, SeedFourteen.chiefBound1088, SeedThirteen.chiefBound1728, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29400 : ChiefCostBound 29400 9730459342276940 :=
  chiefCostBound_edges [(2, 20375456647956), (4, 75456120220), (8, 1199918852), (3, 11343438605572), (5, 170505591450), (25, 49064091), (7, 76222936616), (49, 20199147)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 5, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14700, SeedThirteen.chiefBound7350, SeedThirteen.chiefBound3675, SeedFourteen.chiefBound9800, SeedThirteen.chiefBound5880, SeedThirteen.chiefBound1176, SeedThirteen.chiefBound4200, SeedThirteen.chiefBound600, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29484 : ChiefCostBound 29484 1242620288546450 :=
  chiefCostBound_edges [(2, 3274696693686), (4, 42148895978), (3, 41164567538), (9, 35815154), (27, 229484), (81, 4412), (7, 119659162584), (13, 95154519138)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14742, SeedThirteen.chiefBound7371, SeedFourteen.chiefBound9828, SeedThirteen.chiefBound3276, SeedThirteen.chiefBound1092, SeedThirteen.chiefBound364, SeedThirteen.chiefBound4212, SeedThirteen.chiefBound2268, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29568 : ChiefCostBound 29568 5372884602373211537253734694 :=
  chiefCostBound_edges [(2, 189537215335076804134), (4, 369321104268454), (8, 25897585510), (16, 22124886), (32, 190250), (64, 3510), (128, 234), (3, 3938669171126715526892906), (7, 257918356632780101245060), (11, 167544013391247811423828)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14784, SeedThirteen.chiefBound7392, SeedThirteen.chiefBound3696, SeedThirteen.chiefBound1848, SeedThirteen.chiefBound924, SeedThirteen.chiefBound462, SeedThirteen.chiefBound231, SeedFourteen.chiefBound9856, SeedThirteen.chiefBound4224, SeedFourteen.chiefBound2688, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound29580 : ChiefCostBound 29580 19228821120 :=
  chiefCostBound_edges [(2, 36552720), (4, 1179120), (3, 143253858), (5, 1453718), (17, 572114), (29, 262190)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 17, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound14790, SeedFourteen.chiefBound7395, ordinaryChiefBound9860, ordinaryChiefBound5916, SeedThirteen.chiefBound1740, SeedThirteen.chiefBound1020, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
