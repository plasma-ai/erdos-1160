module

public import Erdos1160.SolvableChiefBounds15

public section

open Finset

namespace Erdos1160.SeedFourteen

open SeedThirteen

theorem chiefBound97 : ChiefCostBound 97 1 :=
  chiefCostBound_edges [(97, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [97] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound101 : ChiefCostBound 101 1 :=
  chiefCostBound_edges [(101, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [101] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound103 : ChiefCostBound 103 1 :=
  chiefCostBound_edges [(103, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [103] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound107 : ChiefCostBound 107 1 :=
  chiefCostBound_edges [(107, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [107] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound109 : ChiefCostBound 109 1 :=
  chiefCostBound_edges [(109, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [109] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound113 : ChiefCostBound 113 1 :=
  chiefCostBound_edges [(113, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [113] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound127 : ChiefCostBound 127 1 :=
  chiefCostBound_edges [(127, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [127] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound134 : ChiefCostBound 134 3 :=
  chiefCostBound_edges [(2, 1), (67, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 67] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound67, SeedThirteen.chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound146 : ChiefCostBound 146 3 :=
  chiefCostBound_edges [(2, 1), (73, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound73, SeedThirteen.chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound183 : ChiefCostBound 183 4 :=
  chiefCostBound_edges [(3, 1), (61, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 61] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound61, SeedThirteen.chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound194 : ChiefCostBound 194 3 :=
  chiefCostBound_edges [(2, 1), (97, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 97] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound97, SeedThirteen.chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound201 : ChiefCostBound 201 4 :=
  chiefCostBound_edges [(3, 1), (67, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 67] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound67, SeedThirteen.chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound205 : ChiefCostBound 205 46 :=
  chiefCostBound_edges [(5, 1), (41, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound41, SeedThirteen.chiefBound5, trivial⟩ (by decide +kernel)

theorem chiefBound214 : ChiefCostBound 214 3 :=
  chiefCostBound_edges [(2, 1), (107, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 107] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound107, SeedThirteen.chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound218 : ChiefCostBound 218 3 :=
  chiefCostBound_edges [(2, 1), (109, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 109] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound109, SeedThirteen.chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound219 : ChiefCostBound 219 4 :=
  chiefCostBound_edges [(3, 1), (73, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound73, SeedThirteen.chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound235 : ChiefCostBound 235 52 :=
  chiefCostBound_edges [(5, 1), (47, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound47, SeedThirteen.chiefBound5, trivial⟩ (by decide +kernel)

theorem chiefBound244 : ChiefCostBound 244 79 :=
  chiefCostBound_edges [(2, 3), (4, 1), (61, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 61] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound122, SeedThirteen.chiefBound61, SeedThirteen.chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound254 : ChiefCostBound 254 3 :=
  chiefCostBound_edges [(2, 1), (127, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 127] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound127, SeedThirteen.chiefBound2, trivial⟩ (by decide +kernel)

theorem chiefBound256 : ChiefCostBound 256 190686502426271208143061249 :=
  chiefCostBound_edges [(2, 520012328115503233), (4, 181515927617), (8, 4054049), (16, 2897), (32, 33), (64, 3), (128, 1), (256, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound128, SeedThirteen.chiefBound64, SeedThirteen.chiefBound32, SeedThirteen.chiefBound16, SeedThirteen.chiefBound8, SeedThirteen.chiefBound4, SeedThirteen.chiefBound2, SeedThirteen.chiefCostBound_one, trivial⟩ (by decide +kernel)

theorem chiefBound265 : ChiefCostBound 265 58 :=
  chiefCostBound_edges [(5, 1), (53, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound53, SeedThirteen.chiefBound5, trivial⟩ (by decide +kernel)

theorem chiefBound301 : ChiefCostBound 301 50 :=
  chiefCostBound_edges [(7, 1), (43, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound43, SeedThirteen.chiefBound7, trivial⟩ (by decide +kernel)

theorem chiefBound305 : ChiefCostBound 305 66 :=
  chiefCostBound_edges [(5, 1), (61, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 61] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound61, SeedThirteen.chiefBound5, trivial⟩ (by decide +kernel)

theorem chiefBound321 : ChiefCostBound 321 4 :=
  chiefCostBound_edges [(3, 1), (107, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 107] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound107, SeedThirteen.chiefBound3, trivial⟩ (by decide +kernel)

theorem chiefBound329 : ChiefCostBound 329 54 :=
  chiefCostBound_edges [(7, 1), (47, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound47, SeedThirteen.chiefBound7, trivial⟩ (by decide +kernel)

theorem chiefBound333 : ChiefCostBound 333 85 :=
  chiefCostBound_edges [(3, 4), (9, 1), (37, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound111, SeedThirteen.chiefBound37, SeedThirteen.chiefBound9, trivial⟩ (by decide +kernel)

theorem chiefBound335 : ChiefCostBound 335 72 :=
  chiefCostBound_edges [(5, 1), (67, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 67] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound67, SeedThirteen.chiefBound5, trivial⟩ (by decide +kernel)

theorem chiefBound341 : ChiefCostBound 341 42 :=
  chiefCostBound_edges [(11, 1), (31, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [11, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound31, SeedThirteen.chiefBound11, trivial⟩ (by decide +kernel)

theorem chiefBound344 : ChiefCostBound 344 1827 :=
  chiefCostBound_edges [(2, 61), (4, 3), (8, 1), (43, 33)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound172, SeedThirteen.chiefBound86, SeedThirteen.chiefBound43, SeedThirteen.chiefBound8, trivial⟩ (by decide +kernel)

theorem chiefBound356 : ChiefCostBound 356 107 :=
  chiefCostBound_edges [(2, 3), (4, 1), (89, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 89] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound178, SeedThirteen.chiefBound89, SeedThirteen.chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound371 : ChiefCostBound 371 60 :=
  chiefCostBound_edges [(7, 1), (53, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound53, SeedThirteen.chiefBound7, trivial⟩ (by decide +kernel)

theorem chiefBound387 : ChiefCostBound 387 91 :=
  chiefCostBound_edges [(3, 4), (9, 1), (43, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound129, SeedThirteen.chiefBound43, SeedThirteen.chiefBound9, trivial⟩ (by decide +kernel)

theorem chiefBound391 : ChiefCostBound 391 40 :=
  chiefCostBound_edges [(17, 1), (23, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [17, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound23, SeedThirteen.chiefBound17, trivial⟩ (by decide +kernel)

theorem chiefBound403 : ChiefCostBound 403 44 :=
  chiefCostBound_edges [(13, 1), (31, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [13, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound31, SeedThirteen.chiefBound13, trivial⟩ (by decide +kernel)

theorem chiefBound407 : ChiefCostBound 407 48 :=
  chiefCostBound_edges [(11, 1), (37, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [11, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound37, SeedThirteen.chiefBound11, trivial⟩ (by decide +kernel)

theorem chiefBound410 : ChiefCostBound 410 322 :=
  chiefCostBound_edges [(2, 46), (5, 3), (41, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound205, SeedThirteen.chiefBound82, SeedThirteen.chiefBound10, trivial⟩ (by decide +kernel)

theorem chiefBound424 : ChiefCostBound 424 2157 :=
  chiefCostBound_edges [(2, 71), (4, 3), (8, 1), (53, 33)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound212, SeedThirteen.chiefBound106, SeedThirteen.chiefBound53, SeedThirteen.chiefBound8, trivial⟩ (by decide +kernel)

theorem chiefBound427 : ChiefCostBound 427 68 :=
  chiefCostBound_edges [(7, 1), (61, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 61] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound61, SeedThirteen.chiefBound7, trivial⟩ (by decide +kernel)

theorem chiefBound428 : ChiefCostBound 428 125 :=
  chiefCostBound_edges [(2, 3), (4, 1), (107, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 107] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound214, chiefBound107, SeedThirteen.chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound437 : ChiefCostBound 437 42 :=
  chiefCostBound_edges [(19, 1), (23, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [19, 23] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound23, SeedThirteen.chiefBound19, trivial⟩ (by decide +kernel)

theorem chiefBound444 : ChiefCostBound 444 972 :=
  chiefCostBound_edges [(2, 28), (4, 4), (3, 55), (37, 21)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 3, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound222, SeedThirteen.chiefBound111, SeedThirteen.chiefBound148, SeedThirteen.chiefBound12, trivial⟩ (by decide +kernel)

theorem chiefBound465 : ChiefCostBound 465 468 :=
  chiefCostBound_edges [(3, 36), (5, 4), (31, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound155, SeedThirteen.chiefBound93, SeedThirteen.chiefBound15, trivial⟩ (by decide +kernel)

theorem chiefBound470 : ChiefCostBound 470 364 :=
  chiefCostBound_edges [(2, 52), (5, 3), (47, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound235, SeedThirteen.chiefBound94, SeedThirteen.chiefBound10, trivial⟩ (by decide +kernel)

theorem chiefBound493 : ChiefCostBound 493 46 :=
  chiefCostBound_edges [(17, 1), (29, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [17, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound29, SeedThirteen.chiefBound17, trivial⟩ (by decide +kernel)

theorem chiefBound508 : ChiefCostBound 508 145 :=
  chiefCostBound_edges [(2, 3), (4, 1), (127, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 127] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound254, chiefBound127, SeedThirteen.chiefBound4, trivial⟩ (by decide +kernel)

theorem chiefBound511 : ChiefCostBound 511 80 :=
  chiefCostBound_edges [(7, 1), (73, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 73] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound73, SeedThirteen.chiefBound7, trivial⟩ (by decide +kernel)

theorem chiefBound517 : ChiefCostBound 517 58 :=
  chiefCostBound_edges [(11, 1), (47, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [11, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound47, SeedThirteen.chiefBound11, trivial⟩ (by decide +kernel)

theorem chiefBound527 : ChiefCostBound 527 48 :=
  chiefCostBound_edges [(17, 1), (31, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [17, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound31, SeedThirteen.chiefBound17, trivial⟩ (by decide +kernel)

theorem chiefBound530 : ChiefCostBound 530 406 :=
  chiefCostBound_edges [(2, 58), (5, 3), (53, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 5, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound265, SeedThirteen.chiefBound106, SeedThirteen.chiefBound10, trivial⟩ (by decide +kernel)

theorem chiefBound531 : ChiefCostBound 531 107 :=
  chiefCostBound_edges [(3, 4), (9, 1), (59, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 59] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound177, SeedThirteen.chiefBound59, SeedThirteen.chiefBound9, trivial⟩ (by decide +kernel)

theorem chiefBound545 : ChiefCostBound 545 114 :=
  chiefCostBound_edges [(5, 1), (109, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [5, 109] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound109, SeedThirteen.chiefBound5, trivial⟩ (by decide +kernel)

theorem chiefBound603 : ChiefCostBound 603 115 :=
  chiefCostBound_edges [(3, 4), (9, 1), (67, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 3, 67] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound201, SeedThirteen.chiefBound67, SeedThirteen.chiefBound9, trivial⟩ (by decide +kernel)

theorem chiefBound615 : ChiefCostBound 615 598 :=
  chiefCostBound_edges [(3, 46), (5, 4), (41, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound205, SeedThirteen.chiefBound123, SeedThirteen.chiefBound15, trivial⟩ (by decide +kernel)

theorem chiefBound629 : ChiefCostBound 629 54 :=
  chiefCostBound_edges [(17, 1), (37, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [17, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound37, SeedThirteen.chiefBound17, trivial⟩ (by decide +kernel)

theorem chiefBound642 : ChiefCostBound 642 28 :=
  chiefCostBound_edges [(2, 4), (3, 3), (107, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 107] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound321, chiefBound214, SeedThirteen.chiefBound6, trivial⟩ (by decide +kernel)

theorem chiefBound645 : ChiefCostBound 645 624 :=
  chiefCostBound_edges [(3, 48), (5, 4), (43, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound215, SeedThirteen.chiefBound129, SeedThirteen.chiefBound15, trivial⟩ (by decide +kernel)

theorem chiefBound656 : ChiefCostBound 656 780329 :=
  chiefCostBound_edges [(2, 1761), (4, 59), (8, 3), (16, 1), (41, 2897)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 41] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound328, SeedThirteen.chiefBound164, SeedThirteen.chiefBound82, SeedThirteen.chiefBound41, SeedThirteen.chiefBound16, trivial⟩ (by decide +kernel)

theorem chiefBound658 : ChiefCostBound 658 378 :=
  chiefCostBound_edges [(2, 54), (7, 3), (47, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 7, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound329, SeedThirteen.chiefBound94, SeedThirteen.chiefBound14, trivial⟩ (by decide +kernel)

theorem chiefBound664 : ChiefCostBound 664 3147 :=
  chiefCostBound_edges [(2, 101), (4, 3), (8, 1), (83, 33)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 83] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound332, SeedThirteen.chiefBound166, SeedThirteen.chiefBound83, SeedThirteen.chiefBound8, trivial⟩ (by decide +kernel)

theorem chiefBound666 : ChiefCostBound 666 907 :=
  chiefCostBound_edges [(2, 85), (3, 28), (9, 3), (37, 24)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound333, SeedThirteen.chiefBound222, SeedThirteen.chiefBound74, SeedThirteen.chiefBound18, trivial⟩ (by decide +kernel)

theorem chiefBound667 : ChiefCostBound 667 52 :=
  chiefCostBound_edges [(23, 1), (29, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [23, 29] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound29, SeedThirteen.chiefBound23, trivial⟩ (by decide +kernel)

theorem chiefBound679 : ChiefCostBound 679 104 :=
  chiefCostBound_edges [(7, 1), (97, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [7, 97] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound97, SeedThirteen.chiefBound7, trivial⟩ (by decide +kernel)

theorem chiefBound682 : ChiefCostBound 682 294 :=
  chiefCostBound_edges [(2, 42), (11, 3), (31, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 11, 31] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound341, SeedThirteen.chiefBound62, SeedThirteen.chiefBound22, trivial⟩ (by decide +kernel)

theorem chiefBound688 : ChiefCostBound 688 836875 :=
  chiefCostBound_edges [(2, 1827), (4, 61), (8, 3), (16, 1), (43, 2897)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound344, SeedThirteen.chiefBound172, SeedThirteen.chiefBound86, SeedThirteen.chiefBound43, SeedThirteen.chiefBound16, trivial⟩ (by decide +kernel)

theorem chiefBound703 : ChiefCostBound 703 56 :=
  chiefCostBound_edges [(19, 1), (37, 1)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [19, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound37, SeedThirteen.chiefBound19, trivial⟩ (by decide +kernel)

theorem chiefBound705 : ChiefCostBound 705 676 :=
  chiefCostBound_edges [(3, 52), (5, 4), (47, 4)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [3, 5, 47] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound235, SeedThirteen.chiefBound141, SeedThirteen.chiefBound15, trivial⟩ (by decide +kernel)

theorem chiefBound740 : ChiefCostBound 740 16958 :=
  chiefCostBound_edges [(2, 294), (4, 42), (5, 55), (37, 23)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 5, 37] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound370, SeedThirteen.chiefBound185, SeedThirteen.chiefBound148, SeedThirteen.chiefBound20, trivial⟩ (by decide +kernel)

theorem chiefBound742 : ChiefCostBound 742 420 :=
  chiefCostBound_edges [(2, 60), (7, 3), (53, 3)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 7, 53] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound371, SeedThirteen.chiefBound106, SeedThirteen.chiefBound14, trivial⟩ (by decide +kernel)

theorem chiefBound768 : ChiefCostBound 768 110217270794283457135290419715 :=
  chiefCostBound_edges [(2, 148569113751820584195), (4, 25484056416899), (8, 277055811), (16, 95075), (32, 507), (64, 21), (128, 3), (256, 1), (3, 190686502426271208143061249)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 3] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨SeedThirteen.chiefBound384, SeedThirteen.chiefBound192, SeedThirteen.chiefBound96, SeedThirteen.chiefBound48, SeedThirteen.chiefBound24, SeedThirteen.chiefBound12, SeedThirteen.chiefBound6, SeedThirteen.chiefBound3, chiefBound256, trivial⟩ (by decide +kernel)

theorem chiefBound774 : ChiefCostBound 774 949 :=
  chiefCostBound_edges [(2, 91), (3, 28), (9, 3), (43, 24)] (by decide) (by decide)
    (chiefDivisorSet_of_factors [2, 3, 3, 43] (by decide) (by decide +kernel) (by decide +kernel))
    ⟨chiefBound387, SeedThirteen.chiefBound258, SeedThirteen.chiefBound86, SeedThirteen.chiefBound18, trivial⟩ (by decide +kernel)

end Erdos1160.SeedFourteen
