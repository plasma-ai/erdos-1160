module

public import Erdos1160.FifteenOrdinaryChiefBounds12

/-! # Chief-factor bounds for the remaining exponent-fifteen solvable subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

open SeedThirteen

theorem ordinaryChiefBound22080 : ChiefCostBound 22080 810428682860905305740 :=
  chiefCostBound_edges [(2, 1199207374278796), (4, 76600890508), (8, 49001772), (16, 401924), (32, 5460), (64, 364), (3, 1190947355349039636), (5, 54490522295282708), (23, 11323105101106364)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 5, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11040, SeedThirteen.chiefBound5520, SeedThirteen.chiefBound2760, SeedThirteen.chiefBound1380, SeedThirteen.chiefBound690, SeedThirteen.chiefBound345, ordinaryChiefBound7360, SeedThirteen.chiefBound4416, SeedThirteen.chiefBound960, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22176 : ChiefCostBound 22176 336977970307559018 :=
  chiefCostBound_edges [(2, 12956859306410), (4, 5928332154), (8, 28900078), (16, 283230), (32, 11394), (3, 369321104268454), (9, 968728375146), (7, 31908506359761), (11, 24860767795337)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 3, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11088, SeedThirteen.chiefBound5544, SeedThirteen.chiefBound2772, SeedThirteen.chiefBound1386, SeedThirteen.chiefBound693, SeedThirteen.chiefBound7392, SeedThirteen.chiefBound2464, SeedThirteen.chiefBound3168, SeedThirteen.chiefBound2016, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22200 : ChiefCostBound 22200 3693759503666 :=
  chiefCostBound_edges [(2, 14336633430), (4, 48961090), (8, 1579806), (3, 13283322373), (5, 106725606), (25, 58284), (37, 20199147)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 5, 5, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11100, SeedThirteen.chiefBound5550, SeedThirteen.chiefBound2775, ordinaryChiefBound7400, ordinaryChiefBound4440, SeedFourteen.chiefBound888, SeedThirteen.chiefBound600, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22264 : ChiefCostBound 22264 62148218233 :=
  chiefCostBound_edges [(2, 479780831), (4, 1639953), (8, 109407), (11, 885898), (121, 1167), (23, 1828234)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 11, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11132, SeedFourteen.chiefBound5566, SeedFourteen.chiefBound2783, SeedThirteen.chiefBound2024, SeedThirteen.chiefBound184, SeedThirteen.chiefBound968, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22308 : ChiefCostBound 22308 30122217860 :=
  chiefCostBound_edges [(2, 90774580), (4, 2929420), (3, 223263105), (11, 2582869), (13, 334952), (169, 556)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 11, 13, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11154, SeedThirteen.chiefBound5577, ordinaryChiefBound7436, SeedThirteen.chiefBound2028, SeedThirteen.chiefBound1716, SeedThirteen.chiefBound132, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22356 : ChiefCostBound 22356 144078244420175414 :=
  chiefCostBound_edges [(2, 421053190061462), (4, 6528627287546), (3, 178064379314), (9, 16773632), (27, 41591), (81, 748), (243, 41), (23, 43771610976750)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 3, 3, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11178, SeedFourteen.chiefBound5589, SeedThirteen.chiefBound7452, SeedThirteen.chiefBound2484, SeedThirteen.chiefBound828, SeedThirteen.chiefBound276, SeedThirteen.chiefBound92, SeedThirteen.chiefBound972, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22360 : ChiefCostBound 22360 31689555966 :=
  chiefCostBound_edges [(2, 239486642), (4, 641910), (8, 42794), (5, 2853400), (13, 1415200), (43, 204610)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 13, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11180, SeedThirteen.chiefBound5590, SeedThirteen.chiefBound2795, ordinaryChiefBound4472, chiefBound1720, SeedThirteen.chiefBound520, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22400 : ChiefCostBound 22400 49659788801106171654213550763 :=
  chiefCostBound_edges [(2, 1810022947652617129899), (4, 3789299444116011), (8, 270064312619), (16, 245833843), (32, 2120773), (64, 41099), (128, 2757), (5, 851237834954680902902948), (25, 251043000411257457415), (7, 1253202221502763795821194)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 5, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11200, SeedThirteen.chiefBound5600, SeedThirteen.chiefBound2800, SeedThirteen.chiefBound1400, SeedThirteen.chiefBound700, SeedThirteen.chiefBound350, SeedThirteen.chiefBound175, SeedThirteen.chiefBound4480, SeedThirteen.chiefBound896, SeedFourteen.chiefBound3200, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22464 : ChiefCostBound 22464 80496719434813624777648 :=
  chiefCostBound_edges [(2, 97637600639924144), (4, 4005590281648), (8, 2241633840), (16, 11762832), (32, 152560), (64, 6736), (3, 15471335560062319585), (9, 23765804896515868), (27, 78870369491469), (13, 15300428566259006168)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 3, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11232, SeedThirteen.chiefBound5616, SeedThirteen.chiefBound2808, SeedThirteen.chiefBound1404, SeedThirteen.chiefBound702, SeedThirteen.chiefBound351, SeedThirteen.chiefBound7488, SeedThirteen.chiefBound2496, SeedThirteen.chiefBound832, SeedThirteen.chiefBound1728, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22500 : ChiefCostBound 22500 299127562832548300884 :=
  chiefCostBound_edges [(2, 776863808581008148), (4, 7225063096807548), (3, 240535253512562880), (9, 531246862176268), (5, 3594210759259), (25, 26388434), (125, 22259), (625, 348)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 5, 5, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11250, SeedThirteen.chiefBound5625, SeedThirteen.chiefBound7500, SeedThirteen.chiefBound2500, SeedThirteen.chiefBound4500, SeedThirteen.chiefBound900, SeedThirteen.chiefBound180, SeedThirteen.chiefBound36, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22560 : ChiefCostBound 22560 7351975114999204 :=
  chiefCostBound_edges [(2, 426315737764), (4, 161821956), (8, 1265420), (16, 10140), (32, 676), (3, 21506854069116), (5, 544924128948), (47, 59090206332)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 5, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11280, SeedFourteen.chiefBound5640, SeedFourteen.chiefBound2820, SeedFourteen.chiefBound1410, SeedFourteen.chiefBound705, ordinaryChiefBound7520, SeedThirteen.chiefBound4512, SeedThirteen.chiefBound480, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22680 : ChiefCostBound 22680 350146694873556678 :=
  chiefCostBound_edges [(2, 476646285572650), (4, 1660607280270), (8, 19291013394), (3, 6228947120646), (9, 2874548454), (27, 10761756), (81, 96628), (5, 35221171258686), (7, 33100243652752)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 3, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11340, SeedThirteen.chiefBound5670, SeedThirteen.chiefBound2835, SeedThirteen.chiefBound7560, SeedThirteen.chiefBound2520, SeedThirteen.chiefBound840, SeedThirteen.chiefBound280, SeedThirteen.chiefBound4536, SeedThirteen.chiefBound3240, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22800 : ChiefCostBound 22800 2237946284796004 :=
  chiefCostBound_edges [(2, 639409663940), (4, 2583189324), (8, 14919580), (16, 481572), (3, 4327849894055), (5, 51044167384), (25, 21756772), (19, 17719409507)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 5, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11400, SeedThirteen.chiefBound5700, SeedThirteen.chiefBound2850, SeedThirteen.chiefBound1425, SeedThirteen.chiefBound7600, SeedThirteen.chiefBound4560, SeedThirteen.chiefBound912, SeedThirteen.chiefBound1200, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22896 : ChiefCostBound 22896 25922064635888 :=
  chiefCostBound_edges [(2, 6714628720), (4, 39975632), (8, 233840), (16, 12176), (3, 17507940209), (9, 77857180), (27, 1150325), (53, 3461620856)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 3, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11448, SeedThirteen.chiefBound5724, SeedThirteen.chiefBound2862, SeedThirteen.chiefBound1431, ordinaryChiefBound7632, ordinaryChiefBound2544, SeedFourteen.chiefBound848, SeedThirteen.chiefBound432, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound22932 : ChiefCostBound 22932 1613058131276 :=
  chiefCostBound_edges [(2, 4852695180), (4, 99838676), (3, 3298477430), (9, 22961381), (7, 35815154), (49, 29811), (13, 63244456)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 7, 7, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11466, SeedFourteen.chiefBound5733, SeedThirteen.chiefBound7644, SeedThirteen.chiefBound2548, SeedThirteen.chiefBound3276, SeedThirteen.chiefBound468, SeedThirteen.chiefBound1764, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23100 : ChiefCostBound 23100 19045000275348 :=
  chiefCostBound_edges [(2, 53605292540), (4, 851220740), (3, 44835380342), (5, 460588288), (25, 190250), (7, 759172052), (11, 332197800)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 5, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11550, SeedFourteen.chiefBound5775, SeedThirteen.chiefBound7700, SeedThirteen.chiefBound4620, SeedThirteen.chiefBound924, SeedThirteen.chiefBound3300, SeedThirteen.chiefBound2100, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23112 : ChiefCostBound 23112 17423213632 :=
  chiefCostBound_edges [(2, 112620320), (4, 343568), (8, 19520), (3, 20658121), (9, 133604), (27, 3939), (107, 4499688)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 3, 107] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11556, SeedFourteen.chiefBound5778, SeedFourteen.chiefBound2889, ordinaryChiefBound7704, ordinaryChiefBound2568, ordinaryChiefBound856, SeedThirteen.chiefBound216, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23184 : ChiefCostBound 23184 58617038112050 :=
  chiefCostBound_edges [(2, 17443158882), (4, 88694854), (8, 549630), (16, 24162), (3, 106300140946), (9, 588501406), (7, 4809865769), (23, 2022234697)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 3, 7, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11592, SeedFourteen.chiefBound5796, SeedFourteen.chiefBound2898, SeedFourteen.chiefBound1449, SeedThirteen.chiefBound7728, SeedThirteen.chiefBound2576, SeedThirteen.chiefBound3312, SeedThirteen.chiefBound1008, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23256 : ChiefCostBound 23256 33340230006 :=
  chiefCostBound_edges [(2, 179822962), (4, 741150), (8, 34434), (3, 102948180), (9, 1090492), (17, 3686265), (19, 3459121)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 17, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11628, SeedThirteen.chiefBound5814, SeedThirteen.chiefBound2907, ordinaryChiefBound7752, ordinaryChiefBound2584, SeedThirteen.chiefBound1368, SeedThirteen.chiefBound1224, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23400 : ChiefCostBound 23400 204757452535328 :=
  chiefCostBound_edges [(2, 496375988496), (4, 1969744480), (8, 39289344), (3, 259498549562), (9, 880434925), (5, 5824721058), (25, 3025977), (13, 5422834110)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 5, 5, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11700, SeedFourteen.chiefBound5850, SeedFourteen.chiefBound2925, SeedThirteen.chiefBound7800, SeedThirteen.chiefBound2600, SeedThirteen.chiefBound4680, SeedThirteen.chiefBound936, SeedThirteen.chiefBound1800, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23408 : ChiefCostBound 23408 15176605376646 :=
  chiefCostBound_edges [(2, 3938507190), (4, 30618410), (8, 166710), (16, 11114), (7, 740708158), (11, 382876290), (19, 131072746)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 7, 11, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11704, SeedThirteen.chiefBound5852, SeedThirteen.chiefBound2926, SeedThirteen.chiefBound1463, chiefBound3344, SeedFourteen.chiefBound2128, SeedThirteen.chiefBound1232, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23436 : ChiefCostBound 23436 190206644270 :=
  chiefCostBound_edges [(2, 510622410), (4, 12659798), (3, 158101718), (9, 765830), (27, 15554), (7, 21762624), (31, 9409920)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 3, 7, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11718, SeedFourteen.chiefBound5859, SeedThirteen.chiefBound7812, SeedThirteen.chiefBound2604, SeedThirteen.chiefBound868, ordinaryChiefBound3348, SeedThirteen.chiefBound756, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23520 : ChiefCostBound 23520 11054094030926130362 :=
  chiefCostBound_edges [(2, 393495367379674), (4, 170505591450), (8, 730928606), (16, 6633370), (32, 214342), (3, 10167580250151215), (5, 662940773996179), (7, 131787905059324), (49, 59090206332)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 3, 5, 7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11760, SeedThirteen.chiefBound5880, SeedThirteen.chiefBound2940, SeedThirteen.chiefBound1470, SeedThirteen.chiefBound735, SeedThirteen.chiefBound7840, SeedThirteen.chiefBound4704, SeedThirteen.chiefBound3360, SeedThirteen.chiefBound480, trivial⟩ (by decide +kernel)

theorem ordinaryChiefBound23616 : ChiefCostBound 23616 111960125373920449609 :=
  chiefCostBound_edges [(2, 149335639090761), (4, 11009246345), (8, 6650017), (16, 69347), (32, 935), (64, 89), (3, 172224312020044652), (9, 656652325973801), (41, 7144901150976164)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 3, 3, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedFourteen.chiefBound11808, SeedFourteen.chiefBound5904, SeedFourteen.chiefBound2952, SeedFourteen.chiefBound1476, SeedThirteen.chiefBound738, SeedThirteen.chiefBound369, ordinaryChiefBound7872, ordinaryChiefBound2624, SeedThirteen.chiefBound576, trivial⟩ (by decide +kernel)

end Erdos1160.FiniteRange
