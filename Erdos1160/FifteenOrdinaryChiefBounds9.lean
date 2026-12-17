module

public import Erdos1160.FifteenOrdinaryChiefBounds8

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound16640 : ChiefCostBound 16640 7129646900580878391634015223858322 :=
  chiefCostBound_edges [(2, 3551409684271062548898962), (4, 239498402653025426), (8, 905674224786), (16, 122758930), (32, 204610), (64, 3494), (128, 126), (256, 18), (5, 483125559489168077007765973005), (13, 145767191352587395217155493893)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 5, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8320, SeedThirteen.chiefBound4160, SeedThirteen.chiefBound2080, SeedThirteen.chiefBound1040, SeedThirteen.chiefBound520, SeedThirteen.chiefBound260, SeedThirteen.chiefBound130, SeedThirteen.chiefBound65, SeedFourteen.chiefBound3328, chiefBound1280, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16800 : ChiefCostBound 16800 4351688892353959624 :=
  chiefCostBound_edges [(2, 159541422766984), (4, 76222936616), (8, 332197800), (16, 3385240), (32, 109416), (3, 3789299444116011), (5, 131787905059324), (25, 68968532948), (7, 225559200909027)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 5, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8400, SeedThirteen.chiefBound4200, SeedThirteen.chiefBound2100, SeedThirteen.chiefBound1050, SeedThirteen.chiefBound525, SeedThirteen.chiefBound5600, SeedThirteen.chiefBound3360, SeedThirteen.chiefBound672, SeedThirteen.chiefBound2400, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16848 : ChiefCostBound 16848 145625232341316328 :=
  chiefCostBound_edges [(2, 42587814718824), (4, 119659162584), (8, 817227640), (16, 20280712), (3, 4005590281648), (9, 2824473889), (27, 15788860), (81, 203725), (13, 46337611367390)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 3, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8424, SeedThirteen.chiefBound4212, SeedThirteen.chiefBound2106, SeedThirteen.chiefBound1053, SeedThirteen.chiefBound5616, SeedThirteen.chiefBound1872, SeedThirteen.chiefBound624, SeedThirteen.chiefBound208, SeedThirteen.chiefBound1296, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16896 : ChiefCostBound 16896 179445675451335355955796425326011905393254532 :=
  chiefCostBound_edges [(2, 430008234725003120283712229716100), (4, 257918356632780101245060), (8, 19802036778429572), (16, 92702172804), (32, 14061700), (64, 30308), (128, 556), (256, 28), (512, 4), (3, 76888384917924651773323750805196488590347), (11, 20849971436190583168354399523057858515971)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8448, SeedThirteen.chiefBound4224, SeedThirteen.chiefBound2112, SeedThirteen.chiefBound1056, SeedThirteen.chiefBound528, SeedThirteen.chiefBound264, SeedThirteen.chiefBound132, SeedThirteen.chiefBound66, SeedThirteen.chiefBound33, ordinaryChiefBound5632, ordinaryChiefBound1536, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound16960 : ChiefCostBound 16960 19597556904116589066 :=
  chiefCostBound_edges [(2, 29952754777866), (4, 3268646410), (8, 2067130), (16, 31694), (32, 406), (64, 58), (5, 1200570550941749), (53, 32194614481925)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 5, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8480, SeedFourteen.chiefBound4240, SeedFourteen.chiefBound2120, SeedFourteen.chiefBound1060, SeedFourteen.chiefBound530, SeedFourteen.chiefBound265, ordinaryChiefBound3392, SeedThirteen.chiefBound320, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17100 : ChiefCostBound 17100 1312159852776 :=
  chiefCostBound_edges [(2, 3974605480), (4, 83171448), (3, 2583189324), (9, 17615953), (5, 50316346), (25, 36567), (19, 26388434)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound8550, ordinaryChiefBound4275, SeedThirteen.chiefBound5700, SeedThirteen.chiefBound1900, SeedThirteen.chiefBound3420, SeedThirteen.chiefBound684, SeedThirteen.chiefBound900, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17136 : ChiefCostBound 17136 29150753312078 :=
  chiefCostBound_edges [(2, 10680109134), (4, 53049274), (8, 407790), (16, 17202), (3, 56295371416), (9, 301708744), (7, 3513210137), (17, 2022234697)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 7, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8568, SeedThirteen.chiefBound4284, SeedThirteen.chiefBound2142, SeedThirteen.chiefBound1071, ordinaryChiefBound5712, SeedFourteen.chiefBound1904, SeedThirteen.chiefBound2448, SeedThirteen.chiefBound1008, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17160 : ChiefCostBound 17160 332377074704 :=
  chiefCostBound_edges [(2, 1342392880), (4, 6797680), (8, 219280), (3, 1189984638), (5, 40234200), (11, 21635502), (13, 17548752)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8580, SeedThirteen.chiefBound4290, SeedThirteen.chiefBound2145, ordinaryChiefBound5720, SeedThirteen.chiefBound3432, SeedThirteen.chiefBound1560, SeedThirteen.chiefBound1320, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17172 : ChiefCostBound 17172 533179349504 :=
  chiefCostBound_edges [(2, 1552429280), (4, 54177632), (3, 39975632), (9, 92531), (27, 1228), (81, 71), (53, 161097354)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8586, SeedFourteen.chiefBound4293, SeedThirteen.chiefBound5724, SeedThirteen.chiefBound1908, SeedThirteen.chiefBound636, SeedThirteen.chiefBound212, SeedThirteen.chiefBound324, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17220 : ChiefCostBound 17220 11111495728 :=
  chiefCostBound_edges [(2, 29296240), (4, 945040), (3, 79926962), (5, 1206320), (7, 1003862), (41, 96980)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 7, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8610, SeedFourteen.chiefBound4305, ordinaryChiefBound5740, SeedThirteen.chiefBound3444, ordinaryChiefBound2460, SeedThirteen.chiefBound420, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17248 : ChiefCostBound 17248 58566005084732369 :=
  chiefCostBound_edges [(2, 3692244379537), (4, 2011454857), (8, 16291431), (16, 181965), (32, 12163), (7, 968728375146), (49, 590457931), (11, 1614863552466)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 7, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8624, SeedThirteen.chiefBound4312, SeedThirteen.chiefBound2156, SeedThirteen.chiefBound1078, SeedThirteen.chiefBound539, SeedThirteen.chiefBound2464, SeedThirteen.chiefBound352, SeedThirteen.chiefBound1568, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17280 : ChiefCostBound 17280 2346867367950893075873124282992 :=
  chiefCostBound_edges [(2, 49290405349737898855024), (4, 64895040140928624), (8, 2709145492592), (16, 1700324080), (32, 8734544), (64, 136304), (128, 5648), (3, 200568238639883612974029137), (9, 135877865356649307593020), (27, 192372668722667997189), (5, 360810140634067577245501272)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8640, SeedThirteen.chiefBound4320, SeedThirteen.chiefBound2160, SeedThirteen.chiefBound1080, SeedThirteen.chiefBound540, SeedThirteen.chiefBound270, SeedThirteen.chiefBound135, ordinaryChiefBound5760, SeedFourteen.chiefBound1920, SeedThirteen.chiefBound640, SeedFourteen.chiefBound3456, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17340 : ChiefCostBound 17340 47557693646 :=
  chiefCostBound_edges [(2, 143042970), (4, 4616262), (3, 347871275), (5, 6148277), (17, 262190), (289, 460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 17, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8670, SeedThirteen.chiefBound4335, SeedThirteen.chiefBound5780, SeedThirteen.chiefBound3468, SeedThirteen.chiefBound1020, SeedThirteen.chiefBound60, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17360 : ChiefCostBound 17360 16971541664910 :=
  chiefCostBound_edges [(2, 4895221662), (4, 37454282), (8, 213690), (16, 14246), (5, 1204909686), (7, 823452076), (31, 45738244)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5, 7, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8680, SeedFourteen.chiefBound4340, SeedFourteen.chiefBound2170, SeedFourteen.chiefBound1085, SeedThirteen.chiefBound3472, SeedThirteen.chiefBound2480, SeedThirteen.chiefBound560, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17400 : ChiefCostBound 17400 1909138891530 :=
  chiefCostBound_edges [(2, 7505769854), (4, 31351530), (8, 1011702), (3, 6798278269), (5, 70967550), (25, 49676), (29, 20199147)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 5, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8700, SeedThirteen.chiefBound4350, SeedThirteen.chiefBound2175, ordinaryChiefBound5800, SeedThirteen.chiefBound3480, SeedThirteen.chiefBound696, SeedThirteen.chiefBound600, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17424 : ChiefCostBound 17424 132096649924484 :=
  chiefCostBound_edges [(2, 50364994884), (4, 249581852), (8, 2010700), (16, 83780), (3, 260107511459), (9, 1408203914), (11, 2527913105), (121, 6501956)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 11, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8712, SeedThirteen.chiefBound4356, SeedThirteen.chiefBound2178, SeedThirteen.chiefBound1089, SeedThirteen.chiefBound5808, SeedThirteen.chiefBound1936, SeedThirteen.chiefBound1584, SeedThirteen.chiefBound144, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17472 : ChiefCostBound 17472 275970256553459926340 :=
  chiefCostBound_edges [(2, 499143604673860), (4, 34163926596), (8, 27015588), (16, 229484), (32, 3900), (64, 260), (3, 398110855474564764), (7, 23765804896515868), (13, 13633463438858068)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8736, SeedThirteen.chiefBound4368, SeedThirteen.chiefBound2184, SeedThirteen.chiefBound1092, SeedThirteen.chiefBound546, SeedThirteen.chiefBound273, SeedThirteen.chiefBound5824, SeedThirteen.chiefBound2496, SeedThirteen.chiefBound1344, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17556 : ChiefCostBound 17556 4196048016 :=
  chiefCostBound_edges [(2, 13781360), (4, 444560), (3, 30618410), (7, 528686), (11, 371618), (19, 190250)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 7, 11, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8778, SeedThirteen.chiefBound4389, SeedThirteen.chiefBound5852, SeedFourteen.chiefBound2508, SeedThirteen.chiefBound1596, SeedThirteen.chiefBound924, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17600 : ChiefCostBound 17600 7183610218644771408287 :=
  chiefCostBound_edges [(2, 12403545274361631), (4, 822016156831), (8, 603397063), (16, 5000105), (32, 75627), (64, 5061), (5, 160425773633932272), (25, 63814085466251), (11, 100450046338140810)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 5, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8800, SeedThirteen.chiefBound4400, SeedThirteen.chiefBound2200, SeedThirteen.chiefBound1100, SeedThirteen.chiefBound550, SeedThirteen.chiefBound275, SeedThirteen.chiefBound3520, SeedThirteen.chiefBound704, SeedThirteen.chiefBound1600, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17640 : ChiefCostBound 17640 131546008358052 :=
  chiefCostBound_edges [(2, 315963594220), (4, 1533203852), (8, 29465300), (3, 170505591450), (9, 564380887), (5, 13038959544), (7, 2874548454), (49, 2244265)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 5, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8820, SeedThirteen.chiefBound4410, SeedThirteen.chiefBound2205, SeedThirteen.chiefBound5880, SeedThirteen.chiefBound1960, SeedThirteen.chiefBound3528, SeedThirteen.chiefBound2520, SeedThirteen.chiefBound360, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17680 : ChiefCostBound 17680 9980026709798 :=
  chiefCostBound_edges [(2, 3002329398), (4, 23351138), (8, 145050), (16, 9670), (5, 782814886), (13, 208845454), (17, 122758930)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5, 13, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8840, SeedThirteen.chiefBound4420, SeedThirteen.chiefBound2210, SeedThirteen.chiefBound1105, chiefBound3536, SeedThirteen.chiefBound1360, SeedThirteen.chiefBound1040, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17784 : ChiefCostBound 17784 23276089566 :=
  chiefCostBound_edges [(2, 121931402), (4, 615870), (8, 27746), (3, 76505184), (9, 797104), (13, 3686265), (19, 3025977)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨ordinaryChiefBound8892, SeedFourteen.chiefBound4446, SeedThirteen.chiefBound2223, SeedThirteen.chiefBound5928, SeedThirteen.chiefBound1976, SeedThirteen.chiefBound1368, SeedThirteen.chiefBound936, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17820 : ChiefCostBound 17820 783036079779038 :=
  chiefCostBound_edges [(2, 2405716637154), (4, 29424227902), (3, 26197471994), (9, 22770026), (27, 152912), (81, 2840), (5, 110696511734), (11, 88491406544)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8910, SeedThirteen.chiefBound4455, SeedThirteen.chiefBound5940, SeedThirteen.chiefBound1980, SeedThirteen.chiefBound660, SeedThirteen.chiefBound220, SeedThirteen.chiefBound3564, SeedThirteen.chiefBound1620, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound17856 : ChiefCostBound 17856 59501100841964411929 :=
  chiefCostBound_edges [(2, 95910353863961), (4, 7099343065), (8, 5197137), (16, 52887), (32, 865), (64, 79), (3, 95323941872293492), (9, 356198177793951), (31, 7144901150976164)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound8928, SeedFourteen.chiefBound4464, SeedFourteen.chiefBound2232, SeedThirteen.chiefBound1116, SeedThirteen.chiefBound558, SeedThirteen.chiefBound279, SeedThirteen.chiefBound5952, SeedThirteen.chiefBound1984, SeedThirteen.chiefBound576, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
