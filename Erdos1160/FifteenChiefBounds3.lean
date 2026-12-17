module

public import Erdos1160.FifteenChiefBounds2

public section

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem chiefBound16720 : ChiefCostBound 16720 9030635318414 :=
  chiefCostBound_edges [(2, 2830215198), (4, 22009898), (8, 141450), (16, 9430), (5, 740708158), (11, 264559240), (19, 90887056)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5, 11, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8360, SeedFourteen.chiefBound4180, SeedFourteen.chiefBound2090, SeedThirteen.chiefBound1045, chiefBound3344, SeedThirteen.chiefBound1520, SeedThirteen.chiefBound880, trivial⟩ (by decide +kernel)

theorem chiefBound16807 : ChiefCostBound 16807 23008941160250081760822190 :=
  chiefCostBound_edges [(7, 33925323525710), (49, 840694), (343, 50), (2401, 1), (16807, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 7, 7, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound2401, SeedThirteen.chiefBound343, SeedThirteen.chiefBound49, SeedThirteen.chiefBound7, SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound16820 : ChiefCostBound 16820 6748417487 :=
  chiefCostBound_edges [(2, 12759687), (4, 851097), (5, 878022), (29, 11318), (841, 23)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 29, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8410, SeedThirteen.chiefBound4205, SeedThirteen.chiefBound3364, SeedThirteen.chiefBound580, SeedThirteen.chiefBound20, trivial⟩ (by decide +kernel)

theorem chiefBound16875 : ChiefCostBound 16875 21253035730903716843 :=
  chiefCostBound_edges [(3, 7225063096807548), (9, 18717462117504), (27, 158947656876), (5, 393328944218), (25, 4405943), (125, 5648), (625, 136)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 5, 5, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound5625, SeedThirteen.chiefBound1875, SeedThirteen.chiefBound625, SeedThirteen.chiefBound3375, SeedThirteen.chiefBound675, SeedThirteen.chiefBound135, SeedThirteen.chiefBound27, trivial⟩ (by decide +kernel)

theorem chiefBound16900 : ChiefCostBound 16900 2479768685866 :=
  chiefCostBound_edges [(2, 6594844498), (4, 213214430), (5, 85458591), (25, 52070), (13, 7187119), (169, 3318)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 5, 13, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8450, SeedThirteen.chiefBound4225, SeedThirteen.chiefBound3380, SeedThirteen.chiefBound676, SeedThirteen.chiefBound1300, SeedThirteen.chiefBound100, trivial⟩ (by decide +kernel)

theorem chiefBound16928 : ChiefCostBound 16928 494797642567538 :=
  chiefCostBound_edges [(2, 55361624786), (4, 23899570), (8, 374550), (16, 3706), (32, 530), (23, 1383489751), (529, 4054049)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 23, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8464, SeedThirteen.chiefBound4232, SeedThirteen.chiefBound2116, SeedThirteen.chiefBound1058, SeedThirteen.chiefBound529, SeedThirteen.chiefBound736, SeedThirteen.chiefBound32, trivial⟩ (by decide +kernel)

theorem chiefBound16940 : ChiefCostBound 16940 544763564210 :=
  chiefCostBound_edges [(2, 1596290814), (4, 51588770), (5, 53332879), (7, 37161929), (11, 3097322), (121, 1748)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 7, 11, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8470, SeedFourteen.chiefBound4235, SeedThirteen.chiefBound3388, SeedThirteen.chiefBound2420, SeedThirteen.chiefBound1540, SeedThirteen.chiefBound140, trivial⟩ (by decide +kernel)

theorem chiefBound17161 : ChiefCostBound 17161 17162 :=
  chiefCostBound_edges [(131, 1), (17161, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [131, 131] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound131, SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound17325 : ChiefCostBound 17325 391584905812 :=
  chiefCostBound_edges [(3, 851220740), (9, 7046186), (5, 16191292), (25, 11394), (7, 29143320), (11, 14486088)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 5, 5, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5775, SeedThirteen.chiefBound1925, SeedThirteen.chiefBound3465, SeedThirteen.chiefBound693, SeedThirteen.chiefBound2475, SeedThirteen.chiefBound1575, trivial⟩ (by decide +kernel)

theorem chiefBound17328 : ChiefCostBound 17328 3249951903235 :=
  chiefCostBound_edges [(2, 1119515211), (4, 8947765), (8, 70423), (16, 4697), (3, 19957605850), (19, 21756772), (361, 95075)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 19, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8664, SeedThirteen.chiefBound4332, SeedThirteen.chiefBound2166, SeedThirteen.chiefBound1083, SeedThirteen.chiefBound5776, SeedThirteen.chiefBound912, SeedThirteen.chiefBound48, trivial⟩ (by decide +kernel)

theorem chiefBound17496 : ChiefCostBound 17496 179256084805120242741441613860609750 :=
  chiefCostBound_edges [(2, 133253599180622452180156742857434), (4, 306107985308939173099320723282), (8, 2244083411269416426849573346), (3, 1989289065579191883209766), (9, 15890346916128786), (27, 30226266750), (81, 4499688), (243, 16980), (729, 507), (2187, 33)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 3, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound8748, chiefBound4374, SeedFourteen.chiefBound2187, SeedThirteen.chiefBound5832, SeedThirteen.chiefBound1944, SeedThirteen.chiefBound648, SeedThirteen.chiefBound216, SeedThirteen.chiefBound72, SeedThirteen.chiefBound24, SeedThirteen.chiefBound8, trivial⟩ (by decide +kernel)

theorem chiefBound17500 : ChiefCostBound 17500 21348585334949047048 :=
  chiefCostBound_edges [(2, 66359553321104424), (4, 1063106023490632), (5, 278612791298), (25, 2120773), (125, 1748), (625, 25), (7, 531246862176268)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 5, 5, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8750, SeedFourteen.chiefBound4375, SeedThirteen.chiefBound3500, SeedThirteen.chiefBound700, SeedThirteen.chiefBound140, SeedThirteen.chiefBound28, SeedThirteen.chiefBound2500, trivial⟩ (by decide +kernel)

theorem chiefBound17576 : ChiefCostBound 17576 27918488018296 :=
  chiefCostBound_edges [(2, 217899914432), (4, 943842188), (8, 63122008), (13, 3180650), (169, 837), (2197, 33)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 13, 13, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8788, SeedThirteen.chiefBound4394, SeedThirteen.chiefBound2197, SeedThirteen.chiefBound1352, SeedThirteen.chiefBound104, SeedThirteen.chiefBound8, trivial⟩ (by decide +kernel)

theorem chiefBound17664 : ChiefCostBound 17664 1815248537272865583904739193236756 :=
  chiefCostBound_edges [(2, 836819823347709290796820), (4, 54490522295282708), (8, 195718985364), (16, 26390740), (32, 43220), (64, 748), (128, 28), (256, 4), (3, 1748639771384347767308540790295), (23, 110217270794283457135290419715)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8832, SeedThirteen.chiefBound4416, SeedThirteen.chiefBound2208, SeedThirteen.chiefBound1104, SeedThirteen.chiefBound552, SeedThirteen.chiefBound276, SeedThirteen.chiefBound138, SeedThirteen.chiefBound69, chiefBound5888, SeedFourteen.chiefBound768, trivial⟩ (by decide +kernel)

theorem chiefBound17672 : ChiefCostBound 17672 356714146 :=
  chiefCostBound_edges [(2, 5487174), (4, 15466), (8, 2210), (47, 1959), (2209, 33)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 47, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8836, SeedThirteen.chiefBound4418, SeedThirteen.chiefBound2209, SeedThirteen.chiefBound376, SeedThirteen.chiefBound8, trivial⟩ (by decide +kernel)

theorem chiefBound17689 : ChiefCostBound 17689 3945947606 :=
  chiefCostBound_edges [(7, 196391), (49, 362), (19, 26675), (361, 50)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 7, 19, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound2527, SeedThirteen.chiefBound361, SeedThirteen.chiefBound931, SeedThirteen.chiefBound49, trivial⟩ (by decide +kernel)

theorem chiefBound17836 : ChiefCostBound 17836 37561210634068 :=
  chiefCostBound_edges [(2, 111602845452), (4, 3610165908), (7, 22961381), (49, 4412), (343, 31), (13, 854793062)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 7, 7, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8918, SeedFourteen.chiefBound4459, SeedThirteen.chiefBound2548, SeedThirteen.chiefBound364, SeedThirteen.chiefBound52, SeedThirteen.chiefBound1372, trivial⟩ (by decide +kernel)

theorem chiefBound17956 : ChiefCostBound 17956 21744734 :=
  chiefCostBound_edges [(2, 31426), (4, 4490), (67, 85), (4489, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 67, 67] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8978, SeedThirteen.chiefBound4489, chiefBound268, SeedThirteen.chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound18200 : ChiefCostBound 18200 19055123139798 :=
  chiefCostBound_edges [(2, 75195314418), (4, 320805550), (8, 10358770), (5, 547134318), (25, 261868), (7, 880434925), (13, 245833843)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 5, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9100, SeedThirteen.chiefBound4550, SeedThirteen.chiefBound2275, SeedThirteen.chiefBound3640, SeedThirteen.chiefBound728, SeedThirteen.chiefBound2600, SeedThirteen.chiefBound1400, trivial⟩ (by decide +kernel)

theorem chiefBound18225 : ChiefCostBound 18225 4254559617509726715399998 :=
  chiefCostBound_edges [(3, 25848480761904710), (9, 37895197142), (27, 4405943), (81, 13598), (243, 329), (729, 26), (5, 198407088653824848578), (25, 169758523325571382)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 3, 3, 3, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound6075, SeedThirteen.chiefBound2025, SeedThirteen.chiefBound675, SeedThirteen.chiefBound225, SeedThirteen.chiefBound75, SeedThirteen.chiefBound25, SeedThirteen.chiefBound3645, SeedThirteen.chiefBound729, trivial⟩ (by decide +kernel)

theorem chiefBound18496 : ChiefCostBound 18496 59764599895573769826 :=
  chiefCostBound_edges [(2, 96345649569506), (4, 11227686050), (8, 8035186), (16, 128334), (32, 2026), (64, 290), (17, 116994578668817), (289, 181515927617)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 17, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9248, SeedThirteen.chiefBound4624, SeedThirteen.chiefBound2312, SeedThirteen.chiefBound1156, SeedThirteen.chiefBound578, SeedThirteen.chiefBound289, SeedFourteen.chiefBound1088, SeedThirteen.chiefBound64, trivial⟩ (by decide +kernel)

theorem chiefBound18768 : ChiefCostBound 18768 410967699496 :=
  chiefCostBound_edges [(2, 132432168), (4, 1054424), (8, 7800), (16, 520), (3, 2534718136), (17, 26390740), (23, 19636396)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 17, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9384, SeedFourteen.chiefBound4692, SeedFourteen.chiefBound2346, SeedFourteen.chiefBound1173, chiefBound6256, SeedThirteen.chiefBound1104, SeedThirteen.chiefBound816, trivial⟩ (by decide +kernel)

theorem chiefBound18769 : ChiefCostBound 18769 18770 :=
  chiefCostBound_edges [(137, 1), (18769, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [137, 137] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound137, SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound18920 : ChiefCostBound 18920 23752912638 :=
  chiefCostBound_edges [(2, 179514602), (4, 551130), (8, 36742), (5, 2456758), (11, 1415200), (43, 163648)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 11, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound9460, SeedFourteen.chiefBound4730, SeedFourteen.chiefBound2365, SeedFourteen.chiefBound3784, chiefBound1720, SeedThirteen.chiefBound440, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
