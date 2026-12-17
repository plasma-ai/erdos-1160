module

public import Erdos1160.FifteenOrdinaryChiefBounds7

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound12544 : ChiefCostBound 12544 8971085307273368533565440400202642 :=
  chiefCostBound_edges [(2, 5075970430004322927088274), (4, 373047296860282386), (8, 1614863552466), (16, 234153010), (32, 453266), (64, 8054), (128, 346), (256, 50), (7, 196365312751466758161237612039), (49, 190686502426271208143061249)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound6272, SeedFourteen.chiefBound3136, SeedThirteen.chiefBound1568, SeedThirteen.chiefBound784, SeedThirteen.chiefBound392, SeedThirteen.chiefBound196, SeedThirteen.chiefBound98, SeedThirteen.chiefBound49, chiefBound1792, SeedFourteen.chiefBound256, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound12780 : ChiefCostBound 12780 805550306 :=
  chiefCostBound_edges [(2, 2099790), (4, 108370), (3, 2616212), (9, 53780), (5, 134327), (71, 22259)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound6390, ordinaryChiefBound3195, ordinaryChiefBound4260, ordinaryChiefBound1420, SeedThirteen.chiefBound2556, SeedThirteen.chiefBound180, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound13020 : ChiefCostBound 13020 5257167648 :=
  chiefCostBound_edges [(2, 17665040), (4, 569840), (3, 37454282), (5, 765830), (7, 635612), (31, 96980)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 7, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound6510, SeedFourteen.chiefBound3255, SeedFourteen.chiefBound4340, SeedThirteen.chiefBound2604, SeedFourteen.chiefBound1860, SeedThirteen.chiefBound420, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound13122 : ChiefCostBound 13122 16096040615265386855354935362356127269102706 :=
  chiefCostBound_edges [(2, 64878470759165072372774275094001386574058), (3, 306107985308939173099320723282), (9, 12697218406564558518), (27, 382049275566), (81, 2767854), (243, 1596), (729, 24), (2187, 3), (6561, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 3, 3, 3, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound6561, chiefBound4374, SeedThirteen.chiefBound1458, SeedThirteen.chiefBound486, SeedThirteen.chiefBound162, SeedThirteen.chiefBound54, SeedThirteen.chiefBound18, SeedThirteen.chiefBound6, SeedThirteen.chiefBound2, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound13392 : ChiefCostBound 13392 9975834539872 :=
  chiefCostBound_edges [(2, 3890152032), (4, 21762624), (8, 189136), (16, 9184), (3, 7099343065), (9, 37231540), (27, 528319), (31, 3461620856)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound6696, ordinaryChiefBound3348, SeedFourteen.chiefBound1674, SeedFourteen.chiefBound837, SeedFourteen.chiefBound4464, SeedThirteen.chiefBound1488, SeedThirteen.chiefBound496, SeedThirteen.chiefBound432, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound13530 : ChiefCostBound 13530 41864880 :=
  chiefCostBound_edges [(2, 1350480), (3, 506430), (5, 10140), (11, 8970), (41, 3120)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5, 11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound6765, ordinaryChiefBound4510, ordinaryChiefBound2706, SeedFourteen.chiefBound1230, SeedThirteen.chiefBound330, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound13932 : ChiefCostBound 13932 379588794774 :=
  chiefCostBound_edges [(2, 1339104370), (4, 43735102), (3, 30880032), (9, 72951), (27, 1068), (81, 61), (43, 161097354)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound6966, ordinaryChiefBound3483, SeedFourteen.chiefBound4644, SeedFourteen.chiefBound1548, SeedThirteen.chiefBound516, SeedThirteen.chiefBound172, SeedThirteen.chiefBound324, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound14080 : ChiefCostBound 14080 4297714773376620094837282891015536 :=
  chiefCostBound_edges [(2, 2285257557752932184478832), (4, 160425773633932272), (8, 650444189616), (16, 90887056), (32, 163648), (64, 2840), (128, 112), (256, 16), (5, 360112601555264013369357705739), (11, 145767191352587395217155493893)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound7040, SeedThirteen.chiefBound3520, SeedThirteen.chiefBound1760, SeedThirteen.chiefBound880, SeedThirteen.chiefBound440, SeedThirteen.chiefBound220, SeedThirteen.chiefBound110, SeedThirteen.chiefBound55, SeedFourteen.chiefBound2816, chiefBound1280, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound14190 : ChiefCostBound 14190 45560080 :=
  chiefCostBound_edges [(2, 1469680), (3, 551130), (5, 10530), (11, 9360), (43, 3120)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5, 11, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound7095, SeedFourteen.chiefBound4730, SeedThirteen.chiefBound2838, ordinaryChiefBound1290, SeedThirteen.chiefBound330, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound14250 : ChiefCostBound 14250 5520960208080 :=
  chiefCostBound_edges [(2, 87696781872), (3, 22482387258), (5, 14919580), (25, 4680), (125, 28), (19, 97508778)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5, 5, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound7125, SeedFourteen.chiefBound4750, SeedThirteen.chiefBound2850, SeedThirteen.chiefBound570, SeedThirteen.chiefBound114, SeedThirteen.chiefBound750, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound14430 : ChiefCostBound 14430 40907600 :=
  chiefCostBound_edges [(2, 1319600), (3, 494850), (5, 9750), (13, 8190), (37, 3510)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5, 13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound7215, ordinaryChiefBound4810, ordinaryChiefBound2886, SeedThirteen.chiefBound1110, SeedThirteen.chiefBound390, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound14508 : ChiefCostBound 14508 308083298 :=
  chiefCostBound_edges [(2, 1003950), (4, 48626), (3, 1230452), (9, 26036), (13, 52887), (31, 29811)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 13, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound7254, ordinaryChiefBound3627, SeedFourteen.chiefBound4836, SeedFourteen.chiefBound1612, SeedThirteen.chiefBound1116, SeedThirteen.chiefBound468, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound14820 : ChiefCostBound 14820 4160785392 :=
  chiefCostBound_edges [(2, 14078960), (4, 454160), (3, 30131378), (5, 619520), (13, 305384), (19, 185954)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound7410, ordinaryChiefBound3705, SeedFourteen.chiefBound4940, SeedThirteen.chiefBound2964, SeedThirteen.chiefBound1140, SeedThirteen.chiefBound780, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound15180 : ChiefCostBound 15180 4835061120 :=
  chiefCostBound_edges [(2, 15750480), (4, 508080), (3, 34977642), (5, 685082), (11, 401924), (23, 152912)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound7590, ordinaryChiefBound3795, ordinaryChiefBound5060, SeedThirteen.chiefBound3036, SeedThirteen.chiefBound1380, SeedThirteen.chiefBound660, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound15390 : ChiefCostBound 15390 4306363563402 :=
  chiefCostBound_edges [(2, 58401169302), (3, 257681754), (9, 405630), (27, 4680), (81, 168), (5, 907431226), (19, 707978672)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 3, 3, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound7695, SeedFourteen.chiefBound5130, SeedThirteen.chiefBound1710, SeedThirteen.chiefBound570, SeedThirteen.chiefBound190, SeedThirteen.chiefBound3078, SeedThirteen.chiefBound810, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16060 : ChiefCostBound 16060 784697042 :=
  chiefCostBound_edges [(2, 1452030), (4, 96802), (5, 96476), (11, 56594), (73, 2840)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 11, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound8030, ordinaryChiefBound4015, ordinaryChiefBound3212, ordinaryChiefBound1460, SeedThirteen.chiefBound220, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16068 : ChiefCostBound 16068 9534860 :=
  chiefCostBound_edges [(2, 22620), (4, 1508), (3, 208412), (13, 2028), (103, 588)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 13, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound8034, ordinaryChiefBound4017, ordinaryChiefBound5356, ordinaryChiefBound1236, SeedThirteen.chiefBound156, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16416 : ChiefCostBound 16416 133728668729499008 :=
  chiefCostBound_edges [(2, 5456543537536), (4, 2724898176), (8, 14605920), (16, 164752), (32, 7552), (3, 51367262165441), (9, 156077399012), (27, 1076088659), (19, 40944664367256)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 3, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound8208, SeedFourteen.chiefBound4104, SeedThirteen.chiefBound2052, SeedThirteen.chiefBound1026, SeedThirteen.chiefBound513, SeedThirteen.chiefBound5472, SeedThirteen.chiefBound1824, SeedThirteen.chiefBound608, SeedThirteen.chiefBound864, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16464 : ChiefCostBound 16464 77468980900992714 :=
  chiefCostBound_edges [(2, 30096499664090), (4, 127360926702), (8, 1024537598), (16, 33164674), (3, 144640842958906), (7, 49162977043), (49, 11000596), (343, 95075)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 7, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8232, SeedThirteen.chiefBound4116, SeedThirteen.chiefBound2058, SeedThirteen.chiefBound1029, SeedThirteen.chiefBound5488, SeedThirteen.chiefBound2352, SeedThirteen.chiefBound336, SeedThirteen.chiefBound48, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16500 : ChiefCostBound 16500 424091487214152 :=
  chiefCostBound_edges [(2, 1393263056520), (4, 22149131768), (3, 979147010430), (5, 759172052), (25, 152912), (125, 556), (11, 8574806630)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 5, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8250, SeedThirteen.chiefBound4125, SeedThirteen.chiefBound5500, SeedThirteen.chiefBound3300, SeedThirteen.chiefBound660, SeedThirteen.chiefBound132, SeedThirteen.chiefBound1500, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16524 : ChiefCostBound 16524 111952363550878358 :=
  chiefCostBound_edges [(2, 372988823068514), (4, 5392673915678), (3, 140177200508), (9, 13603760), (27, 34211), (81, 652), (243, 35), (17, 43771610976750)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 3, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8262, SeedFourteen.chiefBound4131, SeedThirteen.chiefBound5508, SeedThirteen.chiefBound1836, SeedThirteen.chiefBound612, SeedThirteen.chiefBound204, SeedThirteen.chiefBound68, SeedThirteen.chiefBound972, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16560 : ChiefCostBound 16560 41109902888614 :=
  chiefCostBound_edges [(2, 14007006918), (4, 70009346), (8, 495630), (16, 21394), (3, 76600890508), (9, 405075700), (5, 4809865769), (23, 1809848465)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 5, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8280, SeedFourteen.chiefBound4140, SeedFourteen.chiefBound2070, SeedFourteen.chiefBound1035, SeedThirteen.chiefBound5520, SeedThirteen.chiefBound1840, SeedThirteen.chiefBound3312, SeedThirteen.chiefBound720, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16576 : ChiefCostBound 16576 9980972870383506948 :=
  chiefCostBound_edges [(2, 16669263423812), (4, 1882726884), (8, 1334356), (16, 20852), (32, 308), (64, 44), (7, 521449638947877), (37, 40682366391687)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 7, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8288, SeedThirteen.chiefBound4144, SeedThirteen.chiefBound2072, SeedThirteen.chiefBound1036, SeedThirteen.chiefBound518, SeedThirteen.chiefBound259, ordinaryChiefBound2368, SeedThirteen.chiefBound448, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16632 : ChiefCostBound 16632 12569445007770 :=
  chiefCostBound_edges [(2, 33117442390), (4, 175008330), (8, 3834198), (3, 5928332154), (9, 22124886), (27, 211546), (7, 2095266112), (11, 1824611232)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8316, SeedFourteen.chiefBound4158, SeedFourteen.chiefBound2079, SeedThirteen.chiefBound5544, SeedThirteen.chiefBound1848, SeedThirteen.chiefBound616, SeedThirteen.chiefBound2376, SeedThirteen.chiefBound1512, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
