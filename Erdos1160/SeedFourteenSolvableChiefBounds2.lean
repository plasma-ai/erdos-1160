module

public import Erdos1160.SeedFourteenSolvableChiefBounds1

public section

open Finset

namespace Erdos1160.SeedFourteen

open SeedThirteen

theorem chiefBound1533 : ChiefCostBound 1533 1040 :=
  chiefCostBound_edges [(3, 80), (7, 4), (73, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 7, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound511, chiefBound219, SeedThirteen.chiefBound21, trivial⟩ (by decide +kernel)

theorem chiefBound1548 : ChiefCostBound 1548 72951 :=
  chiefCostBound_edges [(2, 949), (4, 91), (3, 1068), (9, 61), (43, 348)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound774, chiefBound387, SeedThirteen.chiefBound516, SeedThirteen.chiefBound172, SeedThirteen.chiefBound36, trivial⟩ (by decide +kernel)

theorem chiefBound1551 : ChiefCostBound 1551 754 :=
  chiefCostBound_edges [(3, 58), (11, 4), (47, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 11, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound517, SeedThirteen.chiefBound141, SeedThirteen.chiefBound33, trivial⟩ (by decide +kernel)

theorem chiefBound1554 : ChiefCostBound 1554 8580 :=
  chiefCostBound_edges [(2, 572), (3, 308), (7, 28), (37, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 7, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound777, SeedThirteen.chiefBound518, SeedThirteen.chiefBound222, SeedThirteen.chiefBound42, trivial⟩ (by decide +kernel)

theorem chiefBound1564 : ChiefCostBound 1564 22352 :=
  chiefCostBound_edges [(2, 280), (4, 40), (17, 41), (23, 35)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 17, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound782, chiefBound391, SeedThirteen.chiefBound92, SeedThirteen.chiefBound68, trivial⟩ (by decide +kernel)

theorem chiefBound1573 : ChiefCostBound 1573 52527 :=
  chiefCostBound_edges [(11, 24), (121, 1), (13, 122)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [11, 11, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound143, SeedThirteen.chiefBound13, SeedThirteen.chiefBound121, trivial⟩ (by decide +kernel)

theorem chiefBound1590 : ChiefCostBound 1590 11310 :=
  chiefCostBound_edges [(2, 754), (3, 406), (5, 28), (53, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound795, chiefBound530, SeedThirteen.chiefBound318, SeedThirteen.chiefBound30, trivial⟩ (by decide +kernel)

theorem chiefBound1595 : ChiefCostBound 1595 18570 :=
  chiefCostBound_edges [(5, 40), (11, 34), (29, 16)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 11, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound319, SeedThirteen.chiefBound145, SeedThirteen.chiefBound55, trivial⟩ (by decide +kernel)

theorem chiefBound1612 : ChiefCostBound 1612 26036 :=
  chiefCostBound_edges [(2, 308), (4, 44), (13, 49), (31, 31)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 13, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound806, chiefBound403, SeedThirteen.chiefBound124, SeedThirteen.chiefBound52, trivial⟩ (by decide +kernel)

theorem chiefBound1615 : ChiefCostBound 1615 15778 :=
  chiefCostBound_edges [(5, 36), (17, 24), (19, 22)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 17, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound323, SeedThirteen.chiefBound95, SeedThirteen.chiefBound85, trivial⟩ (by decide +kernel)

theorem chiefBound1664 : ChiefCostBound 1664 542771709651947246605 :=
  chiefCostBound_edges [(2, 78870369491469), (4, 695719181), (8, 203725), (16, 837), (32, 31), (64, 3), (128, 1), (13, 520012328115503233)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound832, SeedThirteen.chiefBound416, SeedThirteen.chiefBound208, SeedThirteen.chiefBound104, SeedThirteen.chiefBound52, SeedThirteen.chiefBound26, SeedThirteen.chiefBound13, SeedThirteen.chiefBound128, trivial⟩ (by decide +kernel)

theorem chiefBound1665 : ChiefCostBound 1665 40098 :=
  chiefCostBound_edges [(3, 546), (9, 42), (5, 85), (37, 53)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 5, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound555, SeedThirteen.chiefBound185, chiefBound333, SeedThirteen.chiefBound45, trivial⟩ (by decide +kernel)

theorem chiefBound1672 : ChiefCostBound 1672 668782 :=
  chiefCostBound_edges [(2, 10778), (4, 210), (8, 30), (11, 1035), (19, 771)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 11, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound836, SeedThirteen.chiefBound418, SeedThirteen.chiefBound209, SeedThirteen.chiefBound152, SeedThirteen.chiefBound88, trivial⟩ (by decide +kernel)

theorem chiefBound1674 : ChiefCostBound 1674 189136 :=
  chiefCostBound_edges [(2, 9184), (3, 865), (9, 28), (27, 3), (31, 1596)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 3, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound837, SeedThirteen.chiefBound558, SeedThirteen.chiefBound186, SeedThirteen.chiefBound62, SeedThirteen.chiefBound54, trivial⟩ (by decide +kernel)

theorem chiefBound1696 : ChiefCostBound 1696 5061444661 :=
  chiefCostBound_edges [(2, 1150325), (4, 2157), (8, 71), (16, 3), (32, 1), (53, 4054049)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound848, chiefBound424, SeedThirteen.chiefBound212, SeedThirteen.chiefBound106, SeedThirteen.chiefBound53, SeedThirteen.chiefBound32, trivial⟩ (by decide +kernel)

theorem chiefBound1700 : ChiefCostBound 1700 13421843 :=
  chiefCostBound_edges [(2, 149919), (4, 10017), (5, 5018), (25, 35), (17, 3318)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 5, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound850, SeedThirteen.chiefBound425, SeedThirteen.chiefBound340, SeedThirteen.chiefBound68, SeedThirteen.chiefBound100, trivial⟩ (by decide +kernel)

theorem chiefBound1729 : ChiefCostBound 1729 13182 :=
  chiefCostBound_edges [(7, 32), (13, 26), (19, 20)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 13, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound247, SeedThirteen.chiefBound133, SeedThirteen.chiefBound91, trivial⟩ (by decide +kernel)

theorem chiefBound1748 : ChiefCostBound 1748 25526 :=
  chiefCostBound_edges [(2, 294), (4, 42), (19, 41), (23, 37)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 19, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound874, chiefBound437, SeedThirteen.chiefBound92, SeedThirteen.chiefBound76, trivial⟩ (by decide +kernel)

theorem chiefBound1768 : ChiefCostBound 1768 685078 :=
  chiefCostBound_edges [(2, 11042), (4, 210), (8, 30), (13, 969), (17, 837)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 13, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound884, SeedThirteen.chiefBound442, SeedThirteen.chiefBound221, SeedThirteen.chiefBound136, SeedThirteen.chiefBound104, trivial⟩ (by decide +kernel)

theorem chiefBound1776 : ChiefCostBound 1776 46738396 :=
  chiefCostBound_edges [(2, 58284), (4, 972), (8, 28), (16, 4), (3, 673381), (37, 95075)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound888, chiefBound444, SeedThirteen.chiefBound222, SeedThirteen.chiefBound111, SeedThirteen.chiefBound592, SeedThirteen.chiefBound48, trivial⟩ (by decide +kernel)

theorem chiefBound1780 : ChiefCostBound 1780 81698 :=
  chiefCostBound_edges [(2, 658), (4, 94), (5, 107), (89, 23)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 89] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound890, SeedThirteen.chiefBound445, chiefBound356, SeedThirteen.chiefBound20, trivial⟩ (by decide +kernel)

theorem chiefBound1809 : ChiefCostBound 1809 14080 :=
  chiefCostBound_edges [(3, 115), (9, 4), (27, 1), (67, 136)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 67] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound603, chiefBound201, SeedThirteen.chiefBound67, SeedThirteen.chiefBound27, trivial⟩ (by decide +kernel)

theorem chiefBound1827 : ChiefCostBound 1827 32274 :=
  chiefCostBound_edges [(3, 468), (9, 36), (7, 77), (29, 55)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 7, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound609, SeedThirteen.chiefBound203, SeedThirteen.chiefBound261, SeedThirteen.chiefBound63, trivial⟩ (by decide +kernel)

theorem chiefBound1856 : ChiefCostBound 1856 310303742191133 :=
  chiefCostBound_edges [(2, 1925323549), (4, 484061), (8, 1365), (16, 47), (32, 3), (64, 1), (29, 181515927617)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound928, SeedThirteen.chiefBound464, SeedThirteen.chiefBound232, SeedThirteen.chiefBound116, SeedThirteen.chiefBound58, SeedThirteen.chiefBound29, SeedThirteen.chiefBound64, trivial⟩ (by decide +kernel)

theorem chiefBound1860 : ChiefCostBound 1860 635612 :=
  chiefCostBound_edges [(2, 7020), (4, 468), (3, 12620), (5, 876), (31, 460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound930, chiefBound465, SeedThirteen.chiefBound620, SeedThirteen.chiefBound372, SeedThirteen.chiefBound60, trivial⟩ (by decide +kernel)

theorem chiefBound1862 : ChiefCostBound 1862 399581 :=
  chiefCostBound_edges [(2, 26675), (7, 182), (49, 3), (19, 346)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 7, 7, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound931, SeedThirteen.chiefBound266, SeedThirteen.chiefBound38, SeedThirteen.chiefBound98, trivial⟩ (by decide +kernel)

theorem chiefBound1870 : ChiefCostBound 1870 119790 :=
  chiefCostBound_edges [(2, 7986), (5, 196), (11, 154), (17, 112)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 11, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound935, SeedThirteen.chiefBound374, SeedThirteen.chiefBound170, SeedThirteen.chiefBound110, trivial⟩ (by decide +kernel)

theorem chiefBound1880 : ChiefCostBound 1880 1661068 :=
  chiefCostBound_edges [(2, 25628), (4, 364), (8, 52), (5, 1959), (47, 573)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound940, chiefBound470, chiefBound235, SeedThirteen.chiefBound376, SeedThirteen.chiefBound40, trivial⟩ (by decide +kernel)

theorem chiefBound1881 : ChiefCostBound 1881 24738 :=
  chiefCostBound_edges [(3, 390), (9, 30), (11, 67), (19, 59)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 11, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound627, SeedThirteen.chiefBound209, SeedThirteen.chiefBound171, SeedThirteen.chiefBound99, trivial⟩ (by decide +kernel)

theorem chiefBound1887 : ChiefCostBound 1887 702 :=
  chiefCostBound_edges [(3, 54), (17, 4), (37, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 17, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound629, SeedThirteen.chiefBound111, SeedThirteen.chiefBound51, trivial⟩ (by decide +kernel)

theorem chiefBound1904 : ChiefCostBound 1904 301708744 :=
  chiefCostBound_edges [(2, 380536), (4, 6272), (8, 168), (16, 24), (7, 261521), (17, 132391)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 7, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound952, SeedThirteen.chiefBound476, SeedThirteen.chiefBound238, SeedThirteen.chiefBound119, SeedThirteen.chiefBound272, SeedThirteen.chiefBound112, trivial⟩ (by decide +kernel)

theorem chiefBound1917 : ChiefCostBound 1917 14624 :=
  chiefCostBound_edges [(3, 119), (9, 4), (27, 1), (71, 136)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound639, SeedThirteen.chiefBound213, SeedThirteen.chiefBound71, SeedThirteen.chiefBound27, trivial⟩ (by decide +kernel)

theorem chiefBound1920 : ChiefCostBound 1920 135877865356649307593020 :=
  chiefCostBound_edges [(2, 11323105101106364), (4, 59090206332), (8, 9666652), (16, 23852), (32, 460), (64, 28), (128, 4), (3, 192372668722667997189), (5, 148569113751820584195)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound960, SeedThirteen.chiefBound480, SeedThirteen.chiefBound240, SeedThirteen.chiefBound120, SeedThirteen.chiefBound60, SeedThirteen.chiefBound30, SeedThirteen.chiefBound15, SeedThirteen.chiefBound640, SeedThirteen.chiefBound384, trivial⟩ (by decide +kernel)

theorem chiefBound1926 : ChiefCostBound 1926 1397 :=
  chiefCostBound_edges [(2, 155), (3, 28), (9, 3), (107, 24)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 107] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound963, chiefBound642, chiefBound214, SeedThirteen.chiefBound18, trivial⟩ (by decide +kernel)

theorem chiefBound1968 : ChiefCostBound 1968 53731660 :=
  chiefCostBound_edges [(2, 62588), (4, 1036), (8, 28), (16, 4), (3, 780329), (41, 95075)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound984, SeedThirteen.chiefBound492, SeedThirteen.chiefBound246, SeedThirteen.chiefBound123, chiefBound656, SeedThirteen.chiefBound48, trivial⟩ (by decide +kernel)

theorem chiefBound1974 : ChiefCostBound 1974 10530 :=
  chiefCostBound_edges [(2, 702), (3, 378), (7, 28), (47, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 7, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound987, chiefBound658, SeedThirteen.chiefBound282, SeedThirteen.chiefBound42, trivial⟩ (by decide +kernel)

theorem chiefBound1992 : ChiefCostBound 1992 107780 :=
  chiefCostBound_edges [(2, 1708), (4, 28), (8, 4), (3, 3147), (83, 507)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 83] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound996, SeedThirteen.chiefBound498, SeedThirteen.chiefBound249, chiefBound664, SeedThirteen.chiefBound24, trivial⟩ (by decide +kernel)

theorem chiefBound2001 : ChiefCostBound 2001 676 :=
  chiefCostBound_edges [(3, 52), (23, 4), (29, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 23, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound667, SeedThirteen.chiefBound87, SeedThirteen.chiefBound69, trivial⟩ (by decide +kernel)

theorem chiefBound2009 : ChiefCostBound 2009 98923 :=
  chiefCostBound_edges [(7, 48), (49, 1), (41, 50)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 7, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound287, SeedThirteen.chiefBound41, SeedThirteen.chiefBound49, trivial⟩ (by decide +kernel)

theorem chiefBound2014 : ChiefCostBound 2014 504 :=
  chiefCostBound_edges [(2, 72), (19, 3), (53, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 19, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1007, SeedThirteen.chiefBound106, SeedThirteen.chiefBound38, trivial⟩ (by decide +kernel)

theorem chiefBound2032 : ChiefCostBound 2032 5061151 :=
  chiefCostBound_edges [(2, 4599), (4, 145), (8, 3), (16, 1), (127, 2897)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 127] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1016, chiefBound508, chiefBound254, chiefBound127, SeedThirteen.chiefBound16, trivial⟩ (by decide +kernel)

theorem chiefBound2046 : ChiefCostBound 2046 8190 :=
  chiefCostBound_edges [(2, 546), (3, 294), (11, 28), (31, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 11, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1023, chiefBound682, SeedThirteen.chiefBound186, SeedThirteen.chiefBound66, trivial⟩ (by decide +kernel)

theorem chiefBound2070 : ChiefCostBound 2070 495630 :=
  chiefCostBound_edges [(2, 21394), (3, 5460), (9, 196), (5, 809), (23, 683)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 5, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1035, SeedThirteen.chiefBound690, SeedThirteen.chiefBound230, SeedThirteen.chiefBound414, SeedThirteen.chiefBound90, trivial⟩ (by decide +kernel)

theorem chiefBound2079 : ChiefCostBound 2079 3834198 :=
  chiefCostBound_edges [(3, 11394), (9, 234), (27, 18), (7, 6464), (11, 5920)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound693, SeedThirteen.chiefBound231, SeedThirteen.chiefBound77, SeedThirteen.chiefBound297, SeedThirteen.chiefBound189, trivial⟩ (by decide +kernel)

theorem chiefBound2088 : ChiefCostBound 2088 4927705 :=
  chiefCostBound_edges [(2, 49907), (4, 851), (8, 77), (3, 49676), (9, 1365), (29, 16980)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound1044, SeedThirteen.chiefBound522, SeedThirteen.chiefBound261, SeedThirteen.chiefBound696, SeedThirteen.chiefBound232, SeedThirteen.chiefBound72, trivial⟩ (by decide +kernel)

theorem chiefBound2090 : ChiefCostBound 2090 141450 :=
  chiefCostBound_edges [(2, 9430), (5, 210), (11, 168), (19, 112)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 11, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound1045, SeedThirteen.chiefBound418, SeedThirteen.chiefBound190, SeedThirteen.chiefBound110, trivial⟩ (by decide +kernel)

theorem chiefBound2109 : ChiefCostBound 2109 728 :=
  chiefCostBound_edges [(3, 56), (19, 4), (37, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 19, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound703, SeedThirteen.chiefBound111, SeedThirteen.chiefBound57, trivial⟩ (by decide +kernel)

theorem chiefBound2120 : ChiefCostBound 2120 2067130 :=
  chiefCostBound_edges [(2, 31694), (4, 406), (8, 58), (5, 2157), (53, 573)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1060, chiefBound530, chiefBound265, chiefBound424, SeedThirteen.chiefBound40, trivial⟩ (by decide +kernel)

theorem chiefBound2124 : ChiefCostBound 2124 105527 :=
  chiefCostBound_edges [(2, 1061), (4, 107), (3, 1324), (9, 77), (59, 348)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3, 59] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1062, chiefBound531, SeedThirteen.chiefBound708, SeedThirteen.chiefBound236, SeedThirteen.chiefBound36, trivial⟩ (by decide +kernel)

theorem chiefBound2128 : ChiefCostBound 2128 382876290 :=
  chiefCostBound_edges [(2, 448882), (4, 7334), (8, 182), (16, 26), (7, 293491), (19, 132391)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 7, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound1064, SeedThirteen.chiefBound532, SeedThirteen.chiefBound266, SeedThirteen.chiefBound133, SeedThirteen.chiefBound304, SeedThirteen.chiefBound112, trivial⟩ (by decide +kernel)

theorem chiefBound2135 : ChiefCostBound 2135 49586 :=
  chiefCostBound_edges [(5, 68), (7, 66), (61, 12)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 7, 61] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound427, chiefBound305, SeedThirteen.chiefBound35, trivial⟩ (by decide +kernel)

theorem chiefBound2170 : ChiefCostBound 2170 213690 :=
  chiefCostBound_edges [(2, 14246), (5, 266), (7, 252), (31, 84)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 7, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1085, SeedThirteen.chiefBound434, SeedThirteen.chiefBound310, SeedThirteen.chiefBound70, trivial⟩ (by decide +kernel)

theorem chiefBound2176 : ChiefCostBound 2176 860205998159977404945 :=
  chiefCostBound_edges [(2, 116994578668817), (4, 938534545), (8, 261521), (16, 969), (32, 35), (64, 3), (128, 1), (17, 520012328115503233)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1088, SeedThirteen.chiefBound544, SeedThirteen.chiefBound272, SeedThirteen.chiefBound136, SeedThirteen.chiefBound68, SeedThirteen.chiefBound34, SeedThirteen.chiefBound17, SeedThirteen.chiefBound128, trivial⟩ (by decide +kernel)

theorem chiefBound2187 : ChiefCostBound 2187 2244083411269416426849573346 :=
  chiefCostBound_edges [(3, 169758523325571382), (9, 9361038214), (27, 125470), (81, 136), (243, 4), (729, 1), (2187, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 3, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound729, SeedThirteen.chiefBound243, SeedThirteen.chiefBound81, SeedThirteen.chiefBound27, SeedThirteen.chiefBound9, SeedThirteen.chiefBound3, SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound2214 : ChiefCostBound 2214 209456 :=
  chiefCostBound_edges [(2, 10544), (3, 935), (9, 28), (27, 3), (41, 1596)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 3, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1107, SeedThirteen.chiefBound738, SeedThirteen.chiefBound246, SeedThirteen.chiefBound82, SeedThirteen.chiefBound54, trivial⟩ (by decide +kernel)

theorem chiefBound2220 : ChiefCostBound 2220 846410 :=
  chiefCostBound_edges [(2, 8190), (4, 546), (3, 16958), (5, 972), (37, 460)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound1110, SeedThirteen.chiefBound555, chiefBound740, chiefBound444, SeedThirteen.chiefBound60, trivial⟩ (by decide +kernel)

theorem chiefBound2232 : ChiefCostBound 2232 5197137 :=
  chiefCostBound_edges [(2, 52887), (4, 865), (8, 79), (3, 51828), (9, 1431), (31, 16980)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound1116, SeedThirteen.chiefBound558, SeedThirteen.chiefBound279, SeedThirteen.chiefBound744, SeedThirteen.chiefBound248, SeedThirteen.chiefBound72, trivial⟩ (by decide +kernel)

theorem chiefBound2236 : ChiefCostBound 2236 44192 :=
  chiefCostBound_edges [(2, 392), (4, 56), (13, 61), (43, 31)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 13, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound1118, SeedThirteen.chiefBound559, SeedThirteen.chiefBound172, SeedThirteen.chiefBound52, trivial⟩ (by decide +kernel)

theorem chiefBound2254 : ChiefCostBound 2254 543669 :=
  chiefCostBound_edges [(2, 36283), (7, 210), (49, 3), (23, 346)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 7, 7, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1127, SeedThirteen.chiefBound322, SeedThirteen.chiefBound46, SeedThirteen.chiefBound98, trivial⟩ (by decide +kernel)

theorem chiefBound2277 : ChiefCostBound 2277 30466 :=
  chiefCostBound_edges [(3, 442), (9, 34), (11, 71), (23, 59)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 11, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound759, SeedThirteen.chiefBound253, SeedThirteen.chiefBound207, SeedThirteen.chiefBound99, trivial⟩ (by decide +kernel)

theorem chiefBound2299 : ChiefCostBound 2299 83751 :=
  chiefCostBound_edges [(11, 30), (121, 1), (19, 122)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [11, 11, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound209, SeedThirteen.chiefBound19, SeedThirteen.chiefBound121, trivial⟩ (by decide +kernel)

theorem chiefBound2322 : ChiefCostBound 2322 213520 :=
  chiefCostBound_edges [(2, 10816), (3, 949), (9, 28), (27, 3), (43, 1596)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 3, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1161, chiefBound774, SeedThirteen.chiefBound258, SeedThirteen.chiefBound86, SeedThirteen.chiefBound54, trivial⟩ (by decide +kernel)

theorem chiefBound2325 : ChiefCostBound 2325 1141728 :=
  chiefCostBound_edges [(3, 28581), (5, 468), (25, 4), (31, 329)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 5, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound775, chiefBound465, SeedThirteen.chiefBound93, SeedThirteen.chiefBound75, trivial⟩ (by decide +kernel)

theorem chiefBound2346 : ChiefCostBound 2346 7800 :=
  chiefCostBound_edges [(2, 520), (3, 280), (17, 28), (23, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 17, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1173, chiefBound782, SeedThirteen.chiefBound138, SeedThirteen.chiefBound102, trivial⟩ (by decide +kernel)

theorem chiefBound2365 : ChiefCostBound 2365 36742 :=
  chiefCostBound_edges [(5, 54), (11, 48), (43, 16)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 11, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound473, SeedThirteen.chiefBound215, SeedThirteen.chiefBound55, trivial⟩ (by decide +kernel)

theorem chiefBound2375 : ChiefCostBound 2375 726825894 :=
  chiefCostBound_edges [(5, 12069), (25, 24), (125, 1), (19, 81376)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 5, 5, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound475, SeedThirteen.chiefBound95, SeedThirteen.chiefBound19, SeedThirteen.chiefBound125, trivial⟩ (by decide +kernel)

theorem chiefBound2385 : ChiefCostBound 2385 68194 :=
  chiefCostBound_edges [(3, 754), (9, 58), (5, 101), (53, 53)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 5, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound795, chiefBound265, SeedThirteen.chiefBound477, SeedThirteen.chiefBound45, trivial⟩ (by decide +kernel)

theorem chiefBound2394 : ChiefCostBound 2394 453150 :=
  chiefCostBound_edges [(2, 19394), (3, 5070), (9, 182), (7, 781), (19, 697)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 7, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1197, SeedThirteen.chiefBound798, SeedThirteen.chiefBound266, SeedThirteen.chiefBound342, SeedThirteen.chiefBound126, trivial⟩ (by decide +kernel)

theorem chiefBound2398 : ChiefCostBound 2398 840 :=
  chiefCostBound_edges [(2, 120), (11, 3), (109, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 11, 109] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1199, chiefBound218, SeedThirteen.chiefBound22, trivial⟩ (by decide +kernel)

theorem chiefBound2418 : ChiefCostBound 2418 8580 :=
  chiefCostBound_edges [(2, 572), (3, 308), (13, 28), (31, 28)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 13, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound1209, chiefBound806, SeedThirteen.chiefBound186, SeedThirteen.chiefBound78, trivial⟩ (by decide +kernel)

end Erdos1160.SeedFourteen
