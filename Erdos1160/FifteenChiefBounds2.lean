module

public import Erdos1160.FifteenChiefBounds1

public section

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem chiefBound6256 : ChiefCostBound 6256 2534718136 :=
  chiefCostBound_edges [(2, 1416808), (4, 22352), (8, 280), (16, 40), (17, 363575), (23, 261521)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 17, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3128, SeedFourteen.chiefBound1564, SeedFourteen.chiefBound782, SeedFourteen.chiefBound391, SeedThirteen.chiefBound368, SeedThirteen.chiefBound272, trivial⟩ (by decide +kernel)

theorem chiefBound6292 : ChiefCostBound 6292 140846641 :=
  chiefCostBound_edges [(2, 786833), (4, 52527), (11, 6656), (121, 31), (13, 30510)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 11, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3146, SeedFourteen.chiefBound1573, SeedThirteen.chiefBound572, SeedThirteen.chiefBound52, SeedThirteen.chiefBound484, trivial⟩ (by decide +kernel)

theorem chiefBound6400 : ChiefCostBound 6400 1976231098608297123700469548638858 :=
  chiefCostBound_edges [(2, 1253202221502763795821194), (4, 100450046338140810), (8, 496919599754), (16, 77807114), (32, 177658), (64, 3318), (128, 178), (256, 26), (5, 145767191352587395217155493893), (25, 190686502426271208143061249)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3200, SeedThirteen.chiefBound1600, SeedThirteen.chiefBound800, SeedThirteen.chiefBound400, SeedThirteen.chiefBound200, SeedThirteen.chiefBound100, SeedThirteen.chiefBound50, SeedThirteen.chiefBound25, chiefBound1280, SeedFourteen.chiefBound256, trivial⟩ (by decide +kernel)

theorem chiefBound6875 : ChiefCostBound 6875 4056052989173136 :=
  chiefCostBound_edges [(5, 184165886), (25, 5061), (125, 16), (625, 1), (11, 158947656876)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 5, 5, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound1375, SeedThirteen.chiefBound275, SeedThirteen.chiefBound55, SeedThirteen.chiefBound11, SeedThirteen.chiefBound625, trivial⟩ (by decide +kernel)

theorem chiefBound6912 : ChiefCostBound 6912 1080236509709511536019948940754518104 :=
  chiefCostBound_edges [(2, 360810140634067577245501272), (4, 15300428566259006168), (8, 40944664367256), (16, 3461620856), (32, 4499688), (64, 46728), (128, 1596), (256, 136), (3, 125338337657603901119730636808740), (9, 110217270794283457135290419715), (27, 190686502426271208143061249)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3456, SeedThirteen.chiefBound1728, SeedThirteen.chiefBound864, SeedThirteen.chiefBound432, SeedThirteen.chiefBound216, SeedThirteen.chiefBound108, SeedThirteen.chiefBound54, SeedThirteen.chiefBound27, chiefBound2304, SeedFourteen.chiefBound768, SeedFourteen.chiefBound256, trivial⟩ (by decide +kernel)

theorem chiefBound6992 : ChiefCostBound 6992 3184571314 :=
  chiefCostBound_edges [(2, 1622434), (4, 25526), (8, 294), (16, 42), (19, 363575), (23, 293491)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 19, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3496, SeedFourteen.chiefBound1748, SeedFourteen.chiefBound874, SeedFourteen.chiefBound437, SeedThirteen.chiefBound368, SeedThirteen.chiefBound304, trivial⟩ (by decide +kernel)

theorem chiefBound8748 : ChiefCostBound 8748 133253599180622452180156742857434 :=
  chiefCostBound_edges [(2, 306107985308939173099320723282), (4, 2244083411269416426849573346), (3, 2843444060146068421842), (9, 43771610976750), (27, 161097354), (81, 46728), (243, 348), (729, 21), (2187, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound4374, SeedFourteen.chiefBound2187, SeedThirteen.chiefBound2916, SeedThirteen.chiefBound972, SeedThirteen.chiefBound324, SeedThirteen.chiefBound108, SeedThirteen.chiefBound36, SeedThirteen.chiefBound12, SeedThirteen.chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound8855 : ChiefCostBound 8855 50163168 :=
  chiefCostBound_edges [(5, 14818), (7, 12702), (11, 8470), (23, 2686)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 7, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound1771, chiefBound1265, SeedThirteen.chiefBound805, SeedThirteen.chiefBound385, trivial⟩ (by decide +kernel)

theorem chiefBound9135 : ChiefCostBound 9135 112956988 :=
  chiefCostBound_edges [(3, 506320), (9, 12658), (5, 32274), (7, 28738), (29, 6738)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 5, 7, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound3045, SeedThirteen.chiefBound1015, SeedFourteen.chiefBound1827, SeedThirteen.chiefBound1305, SeedThirteen.chiefBound315, trivial⟩ (by decide +kernel)

theorem chiefBound10010 : ChiefCostBound 10010 407647768 :=
  chiefCostBound_edges [(2, 13149928), (5, 99570), (7, 82230), (11, 51150), (13, 40290)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 7, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound5005, SeedThirteen.chiefBound2002, SeedThirteen.chiefBound1430, SeedThirteen.chiefBound910, SeedThirteen.chiefBound770, trivial⟩ (by decide +kernel)

theorem chiefBound11109 : ChiefCostBound 11109 15644208 :=
  chiefCostBound_edges [(3, 391467), (7, 6881), (23, 390), (529, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 7, 23, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound3703, SeedThirteen.chiefBound1587, SeedThirteen.chiefBound483, SeedThirteen.chiefBound21, trivial⟩ (by decide +kernel)

theorem chiefBound12138 : ChiefCostBound 12138 163828240 :=
  chiefCostBound_edges [(2, 5286768), (3, 1983167), (7, 56383), (17, 4680), (289, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 7, 17, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound6069, SeedThirteen.chiefBound4046, SeedThirteen.chiefBound1734, SeedThirteen.chiefBound714, SeedThirteen.chiefBound42, trivial⟩ (by decide +kernel)

theorem chiefBound12915 : ChiefCostBound 12915 258758332 :=
  chiefCostBound_edges [(3, 945040), (9, 23626), (5, 51954), (7, 46450), (41, 6738)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 5, 7, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4305, SeedFourteen.chiefBound1435, SeedThirteen.chiefBound2583, chiefBound1845, SeedThirteen.chiefBound315, trivial⟩ (by decide +kernel)

theorem chiefBound13377 : ChiefCostBound 13377 435249072588 :=
  chiefCostBound_edges [(3, 3610165908), (7, 606446), (49, 260), (343, 4), (13, 33164674)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 7, 7, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4459, SeedThirteen.chiefBound1911, SeedThirteen.chiefBound273, SeedThirteen.chiefBound39, SeedThirteen.chiefBound1029, trivial⟩ (by decide +kernel)

theorem chiefBound13750 : ChiefCostBound 13750 254258077806341952 :=
  chiefCostBound_edges [(2, 4056052989173136), (5, 5682487202), (25, 75627), (125, 112), (625, 3), (11, 4825602348128)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 5, 5, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound6875, SeedThirteen.chiefBound2750, SeedThirteen.chiefBound550, SeedThirteen.chiefBound110, SeedThirteen.chiefBound22, SeedThirteen.chiefBound1250, trivial⟩ (by decide +kernel)

theorem chiefBound13923 : ChiefCostBound 13923 97573180 :=
  chiefCostBound_edges [(3, 452240), (9, 11306), (7, 24882), (13, 17202), (17, 13202)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 7, 13, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4641, SeedThirteen.chiefBound1547, SeedThirteen.chiefBound1989, SeedThirteen.chiefBound1071, SeedThirteen.chiefBound819, trivial⟩ (by decide +kernel)

theorem chiefBound14157 : ChiefCostBound 14157 425728236 :=
  chiefCostBound_edges [(3, 2097462), (9, 52527), (11, 17346), (121, 61), (13, 83780)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 11, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4719, SeedFourteen.chiefBound1573, SeedThirteen.chiefBound1287, SeedThirteen.chiefBound117, SeedThirteen.chiefBound1089, trivial⟩ (by decide +kernel)

theorem chiefBound14259 : ChiefCostBound 14259 19870418 :=
  chiefCostBound_edges [(3, 496859), (7, 1352), (49, 4), (97, 641)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 7, 7, 97] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound4753, chiefBound2037, chiefBound291, SeedThirteen.chiefBound147, trivial⟩ (by decide +kernel)

theorem chiefBound15625 : ChiefCostBound 15625 92519959453754203439331213378921876 :=
  chiefCostBound_edges [(5, 970141990699511721876), (25, 158947656876), (125, 81376), (625, 26), (3125, 1), (15625, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 5, 5, 5, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound3125, SeedThirteen.chiefBound625, SeedThirteen.chiefBound125, SeedThirteen.chiefBound25, SeedThirteen.chiefBound5, SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound15895 : ChiefCostBound 15895 843423682 :=
  chiefCostBound_edges [(5, 172833), (11, 115605), (17, 7986), (289, 16)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 11, 17, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound3179, SeedThirteen.chiefBound1445, SeedThirteen.chiefBound935, SeedThirteen.chiefBound55, trivial⟩ (by decide +kernel)

theorem chiefBound15903 : ChiefCostBound 15903 23679830 :=
  chiefCostBound_edges [(3, 64898), (9, 650), (27, 50), (19, 9184), (31, 7552)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 19, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound5301, chiefBound1767, chiefBound589, SeedFourteen.chiefBound837, SeedThirteen.chiefBound513, trivial⟩ (by decide +kernel)

theorem chiefBound16428 : ChiefCostBound 16428 98394517 :=
  chiefCostBound_edges [(2, 266983), (4, 17801), (3, 2195894), (37, 972), (1369, 21)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 37, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8214, SeedThirteen.chiefBound4107, SeedThirteen.chiefBound5476, SeedFourteen.chiefBound444, SeedThirteen.chiefBound12, trivial⟩ (by decide +kernel)

theorem chiefBound16641 : ChiefCostBound 16641 5007140 :=
  chiefCostBound_edges [(3, 24041), (9, 1850), (43, 91), (1849, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 43, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound5547, SeedThirteen.chiefBound1849, SeedFourteen.chiefBound387, SeedThirteen.chiefBound9, trivial⟩ (by decide +kernel)

theorem chiefBound16660 : ChiefCostBound 16660 455252012486 :=
  chiefCostBound_edges [(2, 1284296294), (4, 41465082), (5, 41860329), (7, 8152562), (49, 5018), (17, 4774845)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 7, 7, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8330, SeedFourteen.chiefBound4165, SeedThirteen.chiefBound3332, SeedThirteen.chiefBound2380, SeedThirteen.chiefBound340, SeedThirteen.chiefBound980, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
