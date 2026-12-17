module

public import Erdos1160.SolvableChiefCostCertificate

public section

namespace Erdos1160.SeedThirteen

theorem chiefBound2 : ChiefCostBound 2 1 :=
  chiefCostBound_edges [(2, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound3 : ChiefCostBound 3 1 :=
  chiefCostBound_edges [(3, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound4 : ChiefCostBound 4 3 :=
  chiefCostBound_edges [(2, 1), (4, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound2, chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound5 : ChiefCostBound 5 1 :=
  chiefCostBound_edges [(5, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound6 : ChiefCostBound 6 3 :=
  chiefCostBound_edges [(2, 1), (3, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound3, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound7 : ChiefCostBound 7 1 :=
  chiefCostBound_edges [(7, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound8 : ChiefCostBound 8 33 :=
  chiefCostBound_edges [(2, 3), (4, 1), (8, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound4, chiefBound2, chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound9 : ChiefCostBound 9 4 :=
  chiefCostBound_edges [(3, 1), (9, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound3, chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound10 : ChiefCostBound 10 3 :=
  chiefCostBound_edges [(2, 1), (5, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound5, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound11 : ChiefCostBound 11 1 :=
  chiefCostBound_edges [(11, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound12 : ChiefCostBound 12 21 :=
  chiefCostBound_edges [(2, 3), (4, 1), (3, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound6, chiefBound3, chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound13 : ChiefCostBound 13 1 :=
  chiefCostBound_edges [(13, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound14 : ChiefCostBound 14 3 :=
  chiefCostBound_edges [(2, 1), (7, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound7, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound15 : ChiefCostBound 15 4 :=
  chiefCostBound_edges [(3, 1), (5, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound5, chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound16 : ChiefCostBound 16 2897 :=
  chiefCostBound_edges [(2, 33), (4, 3), (8, 1), (16, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound8, chiefBound4, chiefBound2, chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound17 : ChiefCostBound 17 1 :=
  chiefCostBound_edges [(17, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound18 : ChiefCostBound 18 24 :=
  chiefCostBound_edges [(2, 4), (3, 3), (9, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound9, chiefBound6, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound19 : ChiefCostBound 19 1 :=
  chiefCostBound_edges [(19, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound20 : ChiefCostBound 20 23 :=
  chiefCostBound_edges [(2, 3), (4, 1), (5, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound10, chiefBound5, chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound21 : ChiefCostBound 21 4 :=
  chiefCostBound_edges [(3, 1), (7, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound7, chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound22 : ChiefCostBound 22 3 :=
  chiefCostBound_edges [(2, 1), (11, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound11, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound23 : ChiefCostBound 23 1 :=
  chiefCostBound_edges [(23, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound24 : ChiefCostBound 24 507 :=
  chiefCostBound_edges [(2, 21), (4, 3), (8, 1), (3, 33)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound12, chiefBound6, chiefBound3, chiefBound8, trivial⟩ (by decide +kernel)

theorem chiefBound25 : ChiefCostBound 25 26 :=
  chiefCostBound_edges [(5, 1), (25, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound5, chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound26 : ChiefCostBound 26 3 :=
  chiefCostBound_edges [(2, 1), (13, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound13, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound27 : ChiefCostBound 27 136 :=
  chiefCostBound_edges [(3, 4), (9, 1), (27, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound9, chiefBound3, chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound28 : ChiefCostBound 28 25 :=
  chiefCostBound_edges [(2, 3), (4, 1), (7, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound14, chiefBound7, chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound29 : ChiefCostBound 29 1 :=
  chiefCostBound_edges [(29, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound30 : ChiefCostBound 30 28 :=
  chiefCostBound_edges [(2, 4), (3, 3), (5, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound15, chiefBound10, chiefBound6, trivial⟩ (by decide +kernel)

theorem chiefBound31 : ChiefCostBound 31 1 :=
  chiefCostBound_edges [(31, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound32 : ChiefCostBound 32 4054049 :=
  chiefCostBound_edges [(2, 2897), (4, 33), (8, 3), (16, 1), (32, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound16, chiefBound8, chiefBound4, chiefBound2, chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound33 : ChiefCostBound 33 4 :=
  chiefCostBound_edges [(3, 1), (11, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound11, chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound34 : ChiefCostBound 34 3 :=
  chiefCostBound_edges [(2, 1), (17, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound17, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound35 : ChiefCostBound 35 12 :=
  chiefCostBound_edges [(5, 1), (7, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound7, chiefBound5, trivial⟩ (by decide +kernel)

theorem chiefBound36 : ChiefCostBound 36 348 :=
  chiefCostBound_edges [(2, 24), (4, 4), (3, 21), (9, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound18, chiefBound9, chiefBound12, chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound37 : ChiefCostBound 37 1 :=
  chiefCostBound_edges [(37, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound38 : ChiefCostBound 38 3 :=
  chiefCostBound_edges [(2, 1), (19, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound19, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound39 : ChiefCostBound 39 4 :=
  chiefCostBound_edges [(3, 1), (13, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound13, chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound40 : ChiefCostBound 40 573 :=
  chiefCostBound_edges [(2, 23), (4, 3), (8, 1), (5, 33)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound20, chiefBound10, chiefBound5, chiefBound8, trivial⟩ (by decide +kernel)

theorem chiefBound41 : ChiefCostBound 41 1 :=
  chiefCostBound_edges [(41, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound42 : ChiefCostBound 42 28 :=
  chiefCostBound_edges [(2, 4), (3, 3), (7, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound21, chiefBound14, chiefBound6, trivial⟩ (by decide +kernel)

theorem chiefBound43 : ChiefCostBound 43 1 :=
  chiefCostBound_edges [(43, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound44 : ChiefCostBound 44 29 :=
  chiefCostBound_edges [(2, 3), (4, 1), (11, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound22, chiefBound11, chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound45 : ChiefCostBound 45 53 :=
  chiefCostBound_edges [(3, 4), (9, 1), (5, 4)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound15, chiefBound5, chiefBound9, trivial⟩ (by decide +kernel)

theorem chiefBound46 : ChiefCostBound 46 3 :=
  chiefCostBound_edges [(2, 1), (23, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound23, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound47 : ChiefCostBound 47 1 :=
  chiefCostBound_edges [(47, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound48 : ChiefCostBound 48 95075 :=
  chiefCostBound_edges [(2, 507), (4, 21), (8, 3), (16, 1), (3, 2897)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound24, chiefBound12, chiefBound6, chiefBound3, chiefBound16, trivial⟩ (by decide +kernel)

theorem chiefBound49 : ChiefCostBound 49 50 :=
  chiefCostBound_edges [(7, 1), (49, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound7, chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound50 : ChiefCostBound 50 178 :=
  chiefCostBound_edges [(2, 26), (5, 3), (25, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound25, chiefBound10, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound51 : ChiefCostBound 51 4 :=
  chiefCostBound_edges [(3, 1), (17, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound17, chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound52 : ChiefCostBound 52 31 :=
  chiefCostBound_edges [(2, 3), (4, 1), (13, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound26, chiefBound13, chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound53 : ChiefCostBound 53 1 :=
  chiefCostBound_edges [(53, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound54 : ChiefCostBound 54 1596 :=
  chiefCostBound_edges [(2, 136), (3, 24), (9, 3), (27, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound27, chiefBound18, chiefBound6, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound55 : ChiefCostBound 55 16 :=
  chiefCostBound_edges [(5, 1), (11, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound11, chiefBound5, trivial⟩ (by decide +kernel)

theorem chiefBound56 : ChiefCostBound 56 639 :=
  chiefCostBound_edges [(2, 25), (4, 3), (8, 1), (7, 33)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound28, chiefBound14, chiefBound7, chiefBound8, trivial⟩ (by decide +kernel)

theorem chiefBound57 : ChiefCostBound 57 4 :=
  chiefCostBound_edges [(3, 1), (19, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound19, chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound58 : ChiefCostBound 58 3 :=
  chiefCostBound_edges [(2, 1), (29, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound29, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound59 : ChiefCostBound 59 1 :=
  chiefCostBound_edges [(59, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [59] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound60 : ChiefCostBound 60 460 :=
  chiefCostBound_edges [(2, 28), (4, 4), (3, 23), (5, 21)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound30, chiefBound15, chiefBound20, chiefBound12, trivial⟩ (by decide +kernel)

theorem chiefBound61 : ChiefCostBound 61 1 :=
  chiefCostBound_edges [(61, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [61] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound62 : ChiefCostBound 62 3 :=
  chiefCostBound_edges [(2, 1), (31, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound31, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound63 : ChiefCostBound 63 55 :=
  chiefCostBound_edges [(3, 4), (9, 1), (7, 4)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound21, chiefBound7, chiefBound9, trivial⟩ (by decide +kernel)

theorem chiefBound64 : ChiefCostBound 64 181515927617 :=
  chiefCostBound_edges [(2, 4054049), (4, 2897), (8, 33), (16, 3), (32, 1), (64, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound32, chiefBound16, chiefBound8, chiefBound4, chiefBound2, chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound65 : ChiefCostBound 65 18 :=
  chiefCostBound_edges [(5, 1), (13, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound13, chiefBound5, trivial⟩ (by decide +kernel)

theorem chiefBound66 : ChiefCostBound 66 28 :=
  chiefCostBound_edges [(2, 4), (3, 3), (11, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound33, chiefBound22, chiefBound6, trivial⟩ (by decide +kernel)

theorem chiefBound67 : ChiefCostBound 67 1 :=
  chiefCostBound_edges [(67, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [67] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound68 : ChiefCostBound 68 35 :=
  chiefCostBound_edges [(2, 3), (4, 1), (17, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 17] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound34, chiefBound17, chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound69 : ChiefCostBound 69 4 :=
  chiefCostBound_edges [(3, 1), (23, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound23, chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound70 : ChiefCostBound 70 84 :=
  chiefCostBound_edges [(2, 12), (5, 3), (7, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 7] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound35, chiefBound14, chiefBound10, trivial⟩ (by decide +kernel)

theorem chiefBound71 : ChiefCostBound 71 1 :=
  chiefCostBound_edges [(71, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [71] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound72 : ChiefCostBound 72 16980 :=
  chiefCostBound_edges [(2, 348), (4, 24), (8, 4), (3, 507), (9, 33)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound36, chiefBound18, chiefBound9, chiefBound24, chiefBound8, trivial⟩ (by decide +kernel)

theorem chiefBound73 : ChiefCostBound 73 1 :=
  chiefCostBound_edges [(73, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound74 : ChiefCostBound 74 3 :=
  chiefCostBound_edges [(2, 1), (37, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound37, chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound75 : ChiefCostBound 75 329 :=
  chiefCostBound_edges [(3, 26), (5, 4), (25, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound25, chiefBound15, chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound76 : ChiefCostBound 76 37 :=
  chiefCostBound_edges [(2, 3), (4, 1), (19, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 19] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound38, chiefBound19, chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound77 : ChiefCostBound 77 18 :=
  chiefCostBound_edges [(7, 1), (11, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 11] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound11, chiefBound7, trivial⟩ (by decide +kernel)

theorem chiefBound78 : ChiefCostBound 78 28 :=
  chiefCostBound_edges [(2, 4), (3, 3), (13, 3)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 13] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound39, chiefBound26, chiefBound6, trivial⟩ (by decide +kernel)

theorem chiefBound79 : ChiefCostBound 79 1 :=
  chiefCostBound_edges [(79, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [79] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound80 : ChiefCostBound 80 112709 :=
  chiefCostBound_edges [(2, 573), (4, 23), (8, 3), (16, 1), (5, 2897)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 5] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound40, chiefBound20, chiefBound10, chiefBound5, chiefBound16, trivial⟩ (by decide +kernel)

theorem chiefBound81 : ChiefCostBound 81 125470 :=
  chiefCostBound_edges [(3, 136), (9, 4), (27, 1), (81, 1)]
    (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound27, chiefBound9, chiefBound3, chiefCostBound_one, trivial⟩ (by decide +kernel)

end Erdos1160.SeedThirteen
