module

public import Erdos1160.FifteenOrdinaryChiefBounds3

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound5016 : ChiefCostBound 5016 64914882 :=
  chiefCostBound_edges [(2, 528686), (4, 5850), (8, 390), (3, 668782), (11, 38916), (19, 30308)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 11, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2508, SeedFourteen.chiefBound1254, SeedThirteen.chiefBound627, SeedFourteen.chiefBound1672, SeedThirteen.chiefBound456, SeedThirteen.chiefBound264, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5056 : ChiefCostBound 5056 3269005052971983 :=
  chiefCostBound_edges [(2, 10208105999), (4, 2204911), (8, 3015), (16, 97), (32, 3), (64, 1), (79, 181515927617)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2528, SeedThirteen.chiefBound1264, SeedThirteen.chiefBound632, SeedThirteen.chiefBound316, SeedThirteen.chiefBound158, SeedThirteen.chiefBound79, SeedThirteen.chiefBound64, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5060 : ChiefCostBound 5060 34977642 :=
  chiefCostBound_edges [(2, 190530), (4, 12702), (5, 14126), (11, 7844), (23, 2840)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound2530, chiefBound1265, SeedThirteen.chiefBound1012, SeedThirteen.chiefBound460, SeedThirteen.chiefBound220, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5356 : ChiefCostBound 5356 208412 :=
  chiefCostBound_edges [(2, 812), (4, 116), (13, 121), (103, 31)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 13, 103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound2678, ordinaryChiefBound1339, ordinaryChiefBound412, SeedThirteen.chiefBound52, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5376 : ChiefCostBound 5376 260479823240861413204699574066260 :=
  chiefCostBound_edges [(2, 167544013391247811423828), (4, 13633463438858068), (8, 68968532948), (16, 11000596), (32, 26004), (64, 492), (128, 28), (256, 4), (3, 196365312751466758161237612039), (7, 110217270794283457135290419715)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2688, SeedThirteen.chiefBound1344, SeedThirteen.chiefBound672, SeedThirteen.chiefBound336, SeedThirteen.chiefBound168, SeedThirteen.chiefBound84, SeedThirteen.chiefBound42, SeedThirteen.chiefBound21, chiefBound1792, SeedFourteen.chiefBound768, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5412 : ChiefCostBound 5412 1658540 :=
  chiefCostBound_edges [(2, 10140), (4, 676), (3, 35132), (11, 1036), (41, 556)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 11, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound2706, ordinaryChiefBound1353, ordinaryChiefBound1804, SeedThirteen.chiefBound492, SeedThirteen.chiefBound132, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5568 : ChiefCostBound 5568 83550010274008028 :=
  chiefCostBound_edges [(2, 265123831452), (4, 34324732), (8, 49676), (16, 844), (32, 28), (64, 4), (3, 310303742191133), (29, 25484056416899)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2784, SeedThirteen.chiefBound1392, SeedThirteen.chiefBound696, SeedThirteen.chiefBound348, SeedThirteen.chiefBound174, SeedThirteen.chiefBound87, SeedFourteen.chiefBound1856, SeedThirteen.chiefBound192, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5632 : ChiefCostBound 5632 76888384917924651773323750805196488590347 :=
  chiefCostBound_edges [(2, 360112601555264013369357705739), (4, 423590815489050169611), (8, 63814085466251), (16, 590457931), (32, 177899), (64, 771), (128, 29), (256, 3), (512, 1), (11, 17900250981552788648560562897971839489)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2816, SeedThirteen.chiefBound1408, SeedThirteen.chiefBound704, SeedThirteen.chiefBound352, SeedThirteen.chiefBound176, SeedThirteen.chiefBound88, SeedThirteen.chiefBound44, SeedThirteen.chiefBound22, SeedThirteen.chiefBound11, ordinaryChiefBound512, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5664 : ChiefCostBound 5664 791112459972 :=
  chiefCostBound_edges [(2, 91689412), (4, 81956), (8, 1324), (16, 28), (32, 4), (3, 6087671419), (59, 277055811)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 59] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2832, SeedThirteen.chiefBound1416, SeedThirteen.chiefBound708, SeedThirteen.chiefBound354, SeedThirteen.chiefBound177, ordinaryChiefBound1888, SeedThirteen.chiefBound96, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5712 : ChiefCostBound 5712 56295371416 :=
  chiefCostBound_edges [(2, 38451480), (4, 320168), (8, 4680), (16, 312), (3, 301708744), (7, 19636396), (17, 11000596)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 7, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2856, SeedThirteen.chiefBound1428, SeedThirteen.chiefBound714, SeedThirteen.chiefBound357, SeedFourteen.chiefBound1904, SeedThirteen.chiefBound816, SeedThirteen.chiefBound336, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5720 : ChiefCostBound 5720 1189984638 :=
  chiefCostBound_edges [(2, 9424562), (4, 82230), (8, 5482), (5, 403768), (11, 204610), (13, 163648)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2860, SeedThirteen.chiefBound1430, SeedThirteen.chiefBound715, SeedThirteen.chiefBound1144, SeedThirteen.chiefBound520, SeedThirteen.chiefBound440, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5740 : ChiefCostBound 5740 79926962 :=
  chiefCostBound_edges [(2, 354390), (4, 23626), (5, 24824), (7, 20210), (41, 1748)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 7, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2870, SeedFourteen.chiefBound1435, SeedThirteen.chiefBound1148, ordinaryChiefBound820, SeedThirteen.chiefBound140, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5760 : ChiefCostBound 5760 200568238639883612974029137 :=
  chiefCostBound_edges [(2, 8385678064219214161), (4, 21950527809873), (8, 1809848465), (16, 2244265), (32, 22259), (64, 683), (128, 53), (3, 135877865356649307593020), (9, 192372668722667997189), (5, 83976502993108997255460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2880, SeedThirteen.chiefBound1440, SeedThirteen.chiefBound720, SeedThirteen.chiefBound360, SeedThirteen.chiefBound180, SeedThirteen.chiefBound90, SeedThirteen.chiefBound45, SeedFourteen.chiefBound1920, SeedThirteen.chiefBound640, SeedFourteen.chiefBound1152, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5772 : ChiefCostBound 5772 1618754 :=
  chiefCostBound_edges [(2, 9750), (4, 650), (3, 34502), (13, 972), (37, 588)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 13, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound2886, ordinaryChiefBound1443, ordinaryChiefBound1924, SeedFourteen.chiefBound444, SeedThirteen.chiefBound156, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5800 : ChiefCostBound 5800 6798278269 :=
  chiefCostBound_edges [(2, 52281983), (4, 379503), (8, 25329), (5, 711154), (25, 1365), (29, 177658)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 5, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2900, SeedThirteen.chiefBound1450, SeedThirteen.chiefBound725, SeedThirteen.chiefBound1160, SeedThirteen.chiefBound232, SeedThirteen.chiefBound200, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5916 : ChiefCostBound 5916 1453718 :=
  chiefCostBound_edges [(2, 8970), (4, 598), (3, 31154), (17, 844), (29, 652)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 17, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2958, SeedFourteen.chiefBound1479, ordinaryChiefBound1972, SeedThirteen.chiefBound348, SeedThirteen.chiefBound204, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound5984 : ChiefCostBound 5984 4827267171636 :=
  chiefCostBound_edges [(2, 584110036), (4, 572356), (8, 9284), (16, 196), (32, 28), (11, 938534545), (17, 590457931)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 11, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound2992, SeedFourteen.chiefBound1496, SeedThirteen.chiefBound748, SeedThirteen.chiefBound374, SeedThirteen.chiefBound187, SeedThirteen.chiefBound544, SeedThirteen.chiefBound352, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6016 : ChiefCostBound 6016 8630099040653121849135 :=
  chiefCostBound_edges [(2, 901132094501807), (4, 4132096495), (8, 956111), (16, 1959), (32, 65), (64, 3), (128, 1), (47, 520012328115503233)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3008, SeedThirteen.chiefBound1504, SeedThirteen.chiefBound752, SeedThirteen.chiefBound376, SeedThirteen.chiefBound188, SeedThirteen.chiefBound94, SeedThirteen.chiefBound47, SeedThirteen.chiefBound128, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6192 : ChiefCostBound 6192 11947310929 :=
  chiefCostBound_edges [(2, 6961737), (4, 72951), (8, 949), (16, 91), (3, 57424900), (9, 836875), (43, 6501956)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3096, SeedFourteen.chiefBound1548, SeedFourteen.chiefBound774, SeedFourteen.chiefBound387, chiefBound2064, SeedFourteen.chiefBound688, SeedThirteen.chiefBound144, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6200 : ChiefCostBound 6200 8153359243 :=
  chiefCostBound_edges [(2, 62466685), (4, 428267), (8, 28581), (5, 796828), (25, 1431), (31, 177658)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 5, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3100, SeedThirteen.chiefBound1550, SeedThirteen.chiefBound775, SeedThirteen.chiefBound1240, SeedThirteen.chiefBound248, SeedThirteen.chiefBound200, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6204 : ChiefCostBound 6204 2081090 :=
  chiefCostBound_edges [(2, 11310), (4, 754), (3, 44294), (11, 1132), (47, 556)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 11, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3102, SeedFourteen.chiefBound1551, ordinaryChiefBound2068, SeedThirteen.chiefBound564, SeedThirteen.chiefBound132, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6264 : ChiefCostBound 6264 3677542576 :=
  chiefCostBound_edges [(2, 20433680), (4, 185072), (8, 8912), (3, 4927705), (9, 49676), (27, 1365), (29, 4499688)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3132, SeedThirteen.chiefBound1566, SeedThirteen.chiefBound783, SeedFourteen.chiefBound2088, SeedThirteen.chiefBound696, SeedThirteen.chiefBound232, SeedThirteen.chiefBound216, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6272 : ChiefCostBound 6272 5075970430004322927088274 :=
  chiefCostBound_edges [(2, 373047296860282386), (4, 1614863552466), (8, 234153010), (16, 453266), (32, 8054), (64, 346), (128, 50), (7, 251043000411257457415), (49, 520012328115503233)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound3136, SeedThirteen.chiefBound1568, SeedThirteen.chiefBound784, SeedThirteen.chiefBound392, SeedThirteen.chiefBound196, SeedThirteen.chiefBound98, SeedThirteen.chiefBound49, SeedThirteen.chiefBound896, SeedThirteen.chiefBound128, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound6390 : ChiefCostBound 6390 2099790 :=
  chiefCostBound_edges [(2, 108370), (3, 14820), (9, 532), (5, 1145), (71, 683)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 5, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound3195, ordinaryChiefBound2130, ordinaryChiefBound710, SeedThirteen.chiefBound1278, SeedThirteen.chiefBound90, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
