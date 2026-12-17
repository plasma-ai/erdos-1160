module

public import Erdos1160.BinaryCycleThreeOrbitCount
public import Erdos1160.HigmanDualInvariantLower
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases

/-!
# Quadratic kernels fixed by a coordinate three-cycle

The coordinate permutation has one fixed coordinate and three orbits of size three.
The fixed space supplies fifteen hyperplanes. A fixed line can also be joined to any
of twenty-one orbit planes in the complementary space. The certificate checks each
carrier for dimension, addition and cycle invariance, and counts distinct carriers
using their signatures.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private abbrev Word := BitVec 10
private abbrev V := Idx 4 → ZMod 2
private abbrev V' := Module.Dual (ZMod 2) V

private def key (p : Idx 4) : ℕ :=
  let i := p.val.1.val
  4 * i + p.val.2.val - i * (i + 1) / 2

private theorem key_covers_bits : ∀ i : Fin 10, ∃ p : Idx 4, key p = i.val := by
  decide +kernel

private def bitVal (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bitVal_injective : Function.Injective bitVal := by decide +kernel

private theorem bitVal_xor (a b : Bool) : bitVal (a ^^ b) = bitVal a + bitVal b := by
  revert a b
  decide +kernel

private def toVector (w : Word) : V := fun p => bitVal (w.getLsbD (key p))

private theorem toVector_injective : Function.Injective toVector := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  obtain ⟨p, hp⟩ := key_covers_bits ⟨i, hi⟩
  have he := congrFun h p
  change bitVal (a.getLsbD (key p)) = bitVal (b.getLsbD (key p)) at he
  rw [hp] at he
  exact bitVal_injective he

private def rotate (w : Word) : Word :=
  BitVec.ofBoolListLE [w.getLsbD 7, w.getLsbD 2, w.getLsbD 5, w.getLsbD 8, w.getLsbD 0,
    w.getLsbD 1, w.getLsbD 3, w.getLsbD 4, w.getLsbD 6, w.getLsbD 9]

private def cycleBack := quadraticPermIndex (binaryCycleThreeFour ^ 2)

private theorem toVector_rotate : ∀ w : Word, ∀ p : Idx 4,
    toVector (rotate w) p = toVector w (cycleBack p) := by
  intro w p
  fin_cases p <;> simp only [toVector, rotate, BitVec.getLsbD_ofBoolListLE] <;> rfl

private noncomputable abbrev Q := quadraticCoordinateEquiv (binaryPermAut binaryCycleThreeFour)
private noncomputable abbrev stdBasis := Pi.basisFun (ZMod 2) (Idx 4)
private noncomputable abbrev toDualVector (w : Word) : V' := stdBasis.toDualEquiv (toVector w)

private theorem cycle_basis (p : Idx 4) : Q (stdBasis p) = stdBasis (cycleBack p) := by
  change Q.toLinearMap (stdBasis p) = _
  rw [quadraticCoordinateEquiv_binaryPermAut]
  revert p
  simp only [stdBasis, Pi.basisFun_apply]
  decide +kernel

private theorem toDualVector_injective : Function.Injective toDualVector :=
  stdBasis.toDualEquiv.injective.comp toVector_injective

private theorem toDualVector_zero : toDualVector 0 = 0 := by
  have h : toVector 0 = 0 := by decide +kernel
  rw [toDualVector, h, map_zero]

private theorem toDualVector_xor (a b : Word) :
    toDualVector (a ^^^ b) = toDualVector a + toDualVector b := by
  rw [← map_add]
  apply congrArg stdBasis.toDualEquiv
  funext p
  simp only [toVector, BitVec.getLsbD_xor, Pi.add_apply]
  exact bitVal_xor _ _

private theorem toDualVector_rotate (w : Word) :
    Q.toLinearMap.dualMap (toDualVector w) = toDualVector (rotate w) := by
  apply stdBasis.ext
  intro p
  change (toDualVector w) (Q (stdBasis p)) = (toDualVector (rotate w)) (stdBasis p)
  rw [cycle_basis]
  simp only [toDualVector, Module.Basis.toDualEquiv_apply, Module.Basis.toDual_eq_equivFun,
    stdBasis, Pi.basisFun_equivFun]
  exact (toVector_rotate w p).symm

/-- Every candidate records the eight words of a fixed hyperplane or the sum
of a fixed line and a nonfixed orbit plane. -/
private def candidateBlocks : Fin 11 → List (List Word) := ![
  [[0, 2, 4, 6, 32, 34, 36, 38],
    [0, 1, 16, 17, 128, 129, 144, 145],
    [0, 7, 50, 53, 145, 150, 163, 164],
    [0, 19, 38, 53, 133, 150, 163, 176],
    [0, 21, 38, 51, 135, 146, 161, 180],
    [0, 23, 35, 52, 134, 145, 165, 178],
    [0, 22, 37, 51, 135, 145, 162, 180],
    [0, 23, 38, 49, 131, 148, 165, 178],
    [0, 17, 38, 55, 129, 144, 167, 182],
    [0, 17, 39, 54, 129, 144, 166, 183],
    [0, 20, 33, 53, 130, 150, 163, 183],
    [0, 3, 48, 51, 132, 135, 180, 183],
    [0, 6, 34, 36, 145, 151, 179, 181],
    [0, 6, 34, 36, 147, 149, 177, 183],
    [0, 5, 18, 23, 160, 165, 178, 183],
    [0, 8, 64, 72, 256, 264, 320, 328],
    [0, 14, 98, 108, 292, 298, 326, 328],
    [0, 38, 74, 108, 268, 298, 326, 352],
    [0, 38, 76, 106, 270, 296, 322, 356],
    [0, 38, 78, 104, 266, 300, 324, 354],
    [0, 44, 70, 106, 270, 290, 328, 356],
    [0, 42, 78, 100, 262, 300, 328, 354],
    [0, 38, 72, 110, 264, 302, 320, 358],
    [0, 46, 72, 102, 264, 294, 320, 366],
    [0, 40, 68, 108, 258, 298, 326, 366],
    [0, 10, 96, 106, 260, 270, 356, 366],
    [0, 12, 66, 78, 288, 300, 354, 366],
    [0, 6, 34, 36, 328, 334, 362, 364],
    [0, 6, 34, 36, 330, 332, 360, 366],
    [0, 25, 201, 208, 328, 337, 385, 408]],
  [[0, 73, 145, 216, 281, 336, 392, 449],
    [0, 81, 137, 216, 281, 328, 400, 449],
    [0, 88, 145, 201, 265, 337, 408, 448],
    [0, 89, 145, 200, 280, 321, 393, 464],
    [0, 89, 152, 193, 273, 328, 393, 464],
    [0, 72, 145, 217, 264, 320, 409, 465],
    [0, 72, 153, 209, 264, 320, 401, 473],
    [0, 65, 136, 201, 272, 337, 408, 473],
    [0, 24, 192, 216, 257, 281, 449, 473],
    [0, 63, 201, 246, 337, 366, 408, 423],
    [0, 61, 214, 235, 328, 373, 414, 419],
    [0, 57, 212, 237, 343, 366, 387, 442],
    [0, 59, 207, 244, 328, 371, 391, 444],
    [0, 27, 235, 240, 366, 373, 389, 414],
    [0, 89, 183, 238, 318, 359, 393, 464],
    [0, 89, 190, 231, 311, 366, 393, 464],
    [0, 75, 183, 252, 315, 368, 396, 455],
    [0, 92, 183, 235, 297, 373, 414, 450],
    [0, 85, 169, 252, 315, 366, 402, 455],
    [0, 111, 183, 216, 281, 374, 430, 449],
    [0, 119, 175, 216, 281, 366, 438, 449],
    [0, 109, 145, 252, 315, 342, 426, 455],
    [0, 105, 183, 222, 317, 340, 394, 483],
    [0, 125, 158, 227, 309, 328, 427, 470],
    [0, 115, 143, 252, 315, 328, 436, 455],
    [0, 31, 237, 242, 328, 343, 421, 442],
    [0, 117, 171, 222, 317, 328, 406, 483],
    [0, 125, 183, 202, 284, 353, 427, 470],
    [0, 126, 183, 201, 303, 337, 408, 486],
    [0, 124, 145, 237, 299, 343, 442, 454]],
  [[0, 125, 145, 236, 314, 327, 427, 470],
    [0, 78, 183, 249, 300, 354, 411, 469],
    [0, 78, 187, 245, 300, 354, 407, 473],
    [0, 120, 183, 207, 267, 371, 444, 452],
    [0, 125, 184, 197, 275, 366, 427, 470],
    [0, 38, 203, 237, 343, 369, 412, 442],
    [0, 38, 205, 235, 339, 373, 414, 440],
    [0, 38, 207, 233, 341, 371, 410, 444],
    [0, 123, 183, 204, 312, 323, 399, 500],
    [0, 123, 188, 199, 307, 328, 399, 500],
    [0, 38, 201, 239, 337, 375, 408, 446],
    [0, 108, 159, 243, 298, 326, 437, 473],
    [0, 106, 183, 221, 270, 356, 441, 467],
    [0, 106, 189, 215, 270, 356, 435, 473],
    [0, 107, 145, 250, 287, 372, 398, 485],
    [0, 108, 183, 219, 298, 326, 413, 497],
    [0, 113, 139, 250, 287, 366, 404, 485],
    [0, 108, 145, 253, 298, 326, 443, 471],
    [0, 122, 145, 235, 271, 373, 414, 484],
    [0, 77, 183, 250, 287, 338, 424, 485],
    [0, 123, 145, 234, 286, 357, 399, 500],
    [0, 123, 154, 225, 277, 366, 399, 500],
    [0, 71, 172, 235, 306, 373, 414, 473],
    [0, 87, 173, 250, 287, 328, 434, 485],
    [0, 90, 183, 237, 269, 343, 442, 480],
    [0, 108, 185, 213, 298, 326, 403, 511],
    [0, 29, 207, 210, 366, 371, 417, 444],
    [0, 95, 183, 232, 282, 325, 429, 498],
    [0, 95, 186, 229, 279, 328, 429, 498],
    [0, 99, 142, 237, 308, 343, 442, 473]],
  [[0, 101, 170, 207, 278, 371, 444, 473],
    [0, 17, 129, 144, 328, 345, 457, 472],
    [0, 17, 129, 144, 329, 344, 456, 473],
    [0, 106, 145, 251, 270, 356, 415, 501],
    [0, 106, 155, 241, 270, 356, 405, 511],
    [0, 103, 174, 201, 310, 337, 408, 511],
    [0, 30, 226, 252, 293, 315, 455, 473],
    [0, 38, 218, 252, 285, 315, 455, 481],
    [0, 38, 222, 248, 283, 317, 453, 483],
    [0, 38, 220, 250, 287, 313, 451, 485],
    [0, 38, 216, 254, 281, 319, 449, 487],
    [0, 79, 145, 222, 317, 370, 428, 483],
    [0, 83, 141, 222, 317, 366, 432, 483],
    [0, 94, 145, 207, 301, 371, 444, 482],
    [0, 72, 183, 255, 264, 320, 447, 503],
    [0, 95, 145, 206, 316, 355, 429, 498],
    [0, 58, 222, 228, 263, 317, 473, 483],
    [0, 72, 191, 247, 264, 320, 439, 511],
    [0, 60, 198, 250, 287, 291, 473, 485],
    [0, 95, 156, 195, 305, 366, 429, 498],
    [0, 97, 138, 235, 276, 373, 414, 511],
    [0, 62, 216, 230, 281, 295, 449, 511],
    [0, 78, 145, 223, 300, 354, 445, 499],
    [0, 69, 168, 237, 274, 343, 442, 511],
    [0, 78, 157, 211, 300, 354, 433, 511],
    [0, 56, 196, 252, 259, 315, 455, 511],
    [0, 67, 140, 207, 304, 371, 444, 511],
    [0, 26, 224, 250, 261, 287, 485, 511],
    [0, 23, 165, 178, 363, 380, 462, 473],
    [0, 23, 165, 178, 366, 377, 459, 476]],
  [[0, 28, 194, 222, 289, 317, 483, 511],
    [0, 51, 135, 180, 349, 366, 474, 489],
    [0, 51, 135, 180, 350, 365, 473, 490],
    [0, 9, 80, 89, 384, 393, 464, 473],
    [0, 53, 150, 163, 335, 378, 473, 492],
    [0, 53, 150, 163, 347, 366, 461, 504],
    [0, 53, 150, 163, 328, 381, 478, 491],
    [0, 53, 150, 163, 348, 361, 458, 511],
    [0, 51, 135, 180, 328, 379, 463, 508],
    [0, 51, 135, 180, 331, 376, 460, 511],
    [0, 38, 145, 183, 328, 366, 473, 511],
    [0, 23, 165, 178, 328, 351, 493, 506],
    [0, 23, 165, 178, 333, 346, 488, 511],
    [0, 17, 129, 144, 366, 383, 495, 510],
    [0, 17, 129, 144, 367, 382, 494, 511],
    [0, 15, 114, 125, 420, 427, 470, 473],
    [0, 38, 91, 125, 397, 427, 470, 496],
    [0, 38, 93, 123, 399, 425, 466, 500],
    [0, 38, 95, 121, 395, 429, 468, 498],
    [0, 45, 86, 123, 399, 418, 473, 500],
    [0, 38, 89, 127, 393, 431, 464, 502],
    [0, 43, 95, 116, 390, 429, 473, 498],
    [0, 47, 89, 118, 393, 422, 464, 511],
    [0, 41, 84, 125, 386, 427, 470, 511],
    [0, 11, 112, 123, 388, 399, 500, 511],
    [0, 13, 82, 95, 416, 429, 498, 511],
    [0, 6, 34, 36, 473, 479, 507, 509],
    [0, 6, 34, 36, 475, 477, 505, 511],
    [0, 6, 34, 36, 512, 518, 546, 548],
    [0, 6, 34, 36, 514, 516, 544, 550]],
  [[0, 17, 129, 144, 512, 529, 641, 656],
    [0, 17, 129, 144, 513, 528, 640, 657],
    [0, 23, 165, 178, 547, 564, 646, 657],
    [0, 23, 165, 178, 550, 561, 643, 660],
    [0, 51, 135, 180, 533, 550, 658, 673],
    [0, 51, 135, 180, 534, 549, 657, 674],
    [0, 53, 150, 163, 519, 562, 657, 676],
    [0, 53, 150, 163, 531, 550, 645, 688],
    [0, 53, 150, 163, 512, 565, 662, 675],
    [0, 53, 150, 163, 532, 545, 642, 695],
    [0, 51, 135, 180, 512, 563, 647, 692],
    [0, 51, 135, 180, 515, 560, 644, 695],
    [0, 38, 145, 183, 512, 550, 657, 695],
    [0, 23, 165, 178, 512, 535, 677, 690],
    [0, 23, 165, 178, 517, 530, 672, 695],
    [0, 17, 129, 144, 550, 567, 679, 694],
    [0, 17, 129, 144, 551, 566, 678, 695],
    [0, 6, 34, 36, 657, 663, 691, 693],
    [0, 6, 34, 36, 659, 661, 689, 695],
    [0, 72, 264, 320, 512, 584, 776, 832],
    [0, 72, 264, 320, 520, 576, 768, 840],
    [0, 78, 300, 354, 550, 616, 778, 836],
    [0, 78, 300, 354, 554, 612, 774, 840],
    [0, 106, 270, 356, 550, 588, 808, 834],
    [0, 106, 270, 356, 556, 582, 802, 840],
    [0, 108, 298, 326, 526, 610, 804, 840],
    [0, 108, 298, 326, 550, 586, 780, 864],
    [0, 108, 298, 326, 512, 620, 810, 838],
    [0, 108, 298, 326, 552, 580, 770, 878],
    [0, 106, 270, 356, 512, 618, 782, 868]],
  [[0, 106, 270, 356, 522, 608, 772, 878],
    [0, 78, 300, 354, 512, 590, 812, 866],
    [0, 78, 300, 354, 524, 578, 800, 878],
    [0, 38, 328, 366, 512, 550, 840, 878],
    [0, 72, 264, 320, 550, 622, 814, 870],
    [0, 72, 264, 320, 558, 614, 806, 878],
    [0, 89, 393, 464, 657, 712, 792, 833],
    [0, 89, 393, 464, 664, 705, 785, 840],
    [0, 216, 281, 449, 585, 657, 848, 904],
    [0, 216, 281, 449, 593, 649, 840, 912],
    [0, 201, 337, 408, 537, 720, 840, 897],
    [0, 201, 337, 408, 600, 657, 777, 960],
    [0, 201, 337, 408, 512, 713, 849, 920],
    [0, 201, 337, 408, 577, 648, 784, 985],
    [0, 216, 281, 449, 512, 728, 793, 961],
    [0, 125, 427, 470, 670, 739, 821, 840],
    [0, 123, 399, 500, 695, 716, 824, 835],
    [0, 123, 399, 500, 700, 711, 819, 840],
    [0, 125, 427, 470, 695, 714, 796, 865],
    [0, 216, 281, 449, 536, 704, 769, 985],
    [0, 95, 429, 498, 695, 744, 794, 837],
    [0, 95, 429, 498, 698, 741, 791, 840],
    [0, 125, 427, 470, 657, 748, 826, 839],
    [0, 125, 427, 470, 696, 709, 787, 878],
    [0, 123, 399, 500, 657, 746, 798, 869],
    [0, 123, 399, 500, 666, 737, 789, 878],
    [0, 95, 429, 498, 657, 718, 828, 867],
    [0, 95, 429, 498, 668, 707, 817, 878],
    [0, 222, 317, 483, 617, 695, 852, 906],
    [0, 222, 317, 483, 629, 683, 840, 918]],
  [[0, 207, 371, 444, 571, 756, 840, 903],
    [0, 207, 371, 444, 632, 695, 779, 964],
    [0, 235, 373, 414, 573, 726, 840, 931],
    [0, 237, 343, 442, 569, 724, 878, 899],
    [0, 252, 315, 455, 587, 695, 880, 908],
    [0, 145, 328, 473, 512, 657, 840, 985],
    [0, 252, 315, 455, 597, 681, 878, 914],
    [0, 235, 373, 414, 604, 695, 809, 962],
    [0, 252, 315, 455, 621, 657, 854, 938],
    [0, 252, 315, 455, 627, 655, 840, 948],
    [0, 237, 343, 442, 636, 657, 811, 966],
    [0, 250, 287, 485, 619, 657, 884, 910],
    [0, 250, 287, 485, 625, 651, 878, 916],
    [0, 235, 373, 414, 539, 752, 878, 901],
    [0, 250, 287, 485, 589, 695, 850, 936],
    [0, 38, 473, 511, 657, 695, 840, 878],
    [0, 250, 287, 485, 599, 685, 840, 946],
    [0, 207, 371, 444, 550, 745, 853, 922],
    [0, 237, 343, 442, 543, 754, 840, 933],
    [0, 235, 373, 414, 634, 657, 783, 996],
    [0, 207, 371, 444, 613, 682, 790, 985],
    [0, 237, 343, 442, 550, 715, 881, 924],
    [0, 237, 343, 442, 602, 695, 781, 992],
    [0, 235, 373, 414, 550, 717, 851, 952],
    [0, 89, 393, 464, 695, 750, 830, 871],
    [0, 89, 393, 464, 702, 743, 823, 878],
    [0, 237, 343, 442, 611, 654, 820, 985],
    [0, 235, 373, 414, 583, 684, 818, 985],
    [0, 207, 371, 444, 541, 722, 878, 929],
    [0, 222, 317, 483, 550, 760, 795, 965]],
  [[0, 222, 317, 483, 591, 657, 882, 940],
    [0, 222, 317, 483, 595, 653, 878, 944],
    [0, 250, 287, 485, 550, 732, 825, 963],
    [0, 222, 317, 483, 570, 740, 775, 985],
    [0, 250, 287, 485, 572, 710, 803, 985],
    [0, 207, 371, 444, 606, 657, 813, 994],
    [0, 235, 373, 414, 512, 747, 885, 926],
    [0, 252, 315, 455, 542, 738, 805, 985],
    [0, 252, 315, 455, 550, 730, 797, 993],
    [0, 89, 393, 464, 512, 601, 905, 976],
    [0, 89, 393, 464, 521, 592, 896, 985],
    [0, 237, 343, 442, 512, 749, 855, 954],
    [0, 252, 315, 455, 512, 764, 827, 967],
    [0, 235, 373, 414, 609, 650, 788, 1023],
    [0, 237, 343, 442, 581, 680, 786, 1023],
    [0, 252, 315, 455, 568, 708, 771, 1023],
    [0, 207, 371, 444, 512, 719, 883, 956],
    [0, 250, 287, 485, 512, 762, 799, 997],
    [0, 216, 281, 449, 623, 695, 886, 942],
    [0, 216, 281, 449, 631, 687, 878, 950],
    [0, 207, 371, 444, 579, 652, 816, 1023],
    [0, 201, 337, 408, 575, 758, 878, 935],
    [0, 145, 366, 511, 550, 695, 840, 985],
    [0, 222, 317, 483, 512, 734, 829, 995],
    [0, 250, 287, 485, 538, 736, 773, 1023],
    [0, 201, 337, 408, 638, 695, 815, 998],
    [0, 222, 317, 483, 540, 706, 801, 1023],
    [0, 183, 328, 511, 550, 657, 878, 985],
    [0, 183, 366, 473, 512, 695, 878, 985],
    [0, 183, 366, 473, 550, 657, 840, 1023]],
  [[0, 201, 337, 408, 550, 751, 887, 958],
    [0, 201, 337, 408, 615, 686, 822, 1023],
    [0, 183, 328, 511, 512, 695, 840, 1023],
    [0, 216, 281, 449, 550, 766, 831, 999],
    [0, 95, 429, 498, 550, 633, 907, 980],
    [0, 95, 429, 498, 555, 628, 902, 985],
    [0, 216, 281, 449, 574, 742, 807, 1023],
    [0, 123, 399, 500, 550, 605, 937, 978],
    [0, 123, 399, 500, 557, 598, 930, 985],
    [0, 125, 427, 470, 527, 626, 932, 985],
    [0, 125, 427, 470, 550, 603, 909, 1008],
    [0, 145, 366, 511, 512, 657, 878, 1023],
    [0, 125, 427, 470, 512, 637, 939, 982],
    [0, 125, 427, 470, 553, 596, 898, 1023],
    [0, 123, 399, 500, 512, 635, 911, 1012],
    [0, 123, 399, 500, 523, 624, 900, 1023],
    [0, 145, 328, 473, 550, 695, 878, 1023],
    [0, 95, 429, 498, 512, 607, 941, 1010],
    [0, 95, 429, 498, 525, 594, 928, 1023],
    [0, 72, 264, 320, 657, 729, 921, 977],
    [0, 72, 264, 320, 665, 721, 913, 985],
    [0, 89, 393, 464, 550, 639, 943, 1014],
    [0, 89, 393, 464, 559, 630, 934, 1023],
    [0, 6, 34, 36, 840, 846, 874, 876],
    [0, 6, 34, 36, 842, 844, 872, 878],
    [0, 38, 473, 511, 512, 550, 985, 1023],
    [0, 78, 300, 354, 695, 761, 923, 981],
    [0, 78, 300, 354, 699, 757, 919, 985],
    [0, 106, 270, 356, 695, 733, 953, 979],
    [0, 106, 270, 356, 701, 727, 947, 985]],
  [[0, 108, 298, 326, 671, 755, 949, 985],
    [0, 108, 298, 326, 695, 731, 925, 1009],
    [0, 108, 298, 326, 657, 765, 955, 983],
    [0, 108, 298, 326, 697, 725, 915, 1023],
    [0, 106, 270, 356, 657, 763, 927, 1013],
    [0, 106, 270, 356, 667, 753, 917, 1023],
    [0, 78, 300, 354, 657, 735, 957, 1011],
    [0, 78, 300, 354, 669, 723, 945, 1023],
    [0, 38, 328, 366, 657, 695, 985, 1023],
    [0, 72, 264, 320, 695, 767, 959, 1015],
    [0, 72, 264, 320, 703, 759, 951, 1023],
    [0, 17, 129, 144, 840, 857, 969, 984],
    [0, 17, 129, 144, 841, 856, 968, 985],
    [0, 23, 165, 178, 875, 892, 974, 985],
    [0, 23, 165, 178, 878, 889, 971, 988],
    [0, 51, 135, 180, 861, 878, 986, 1001],
    [0, 51, 135, 180, 862, 877, 985, 1002],
    [0, 53, 150, 163, 847, 890, 985, 1004],
    [0, 53, 150, 163, 859, 878, 973, 1016],
    [0, 53, 150, 163, 840, 893, 990, 1003],
    [0, 53, 150, 163, 860, 873, 970, 1023],
    [0, 51, 135, 180, 840, 891, 975, 1020],
    [0, 51, 135, 180, 843, 888, 972, 1023],
    [0, 38, 145, 183, 840, 878, 985, 1023],
    [0, 23, 165, 178, 840, 863, 1005, 1018],
    [0, 23, 165, 178, 845, 858, 1000, 1023],
    [0, 17, 129, 144, 878, 895, 1007, 1022],
    [0, 17, 129, 144, 879, 894, 1006, 1023],
    [0, 6, 34, 36, 985, 991, 1019, 1021],
    [0, 6, 34, 36, 987, 989, 1017, 1023]]
]

private def rows : List (List Word) := (List.finRange 11).flatMap candidateBlocks

private def candidates : List (Finset Word) := rows.map List.toFinset

private def certifiedSpaces : Finset (Finset Word) := candidates.toFinset

private def goodSpace (s : Finset Word) : Prop :=
  s.card = 8 ∧ 0 ∈ s ∧ (∀ a ∈ s, rotate a ∈ s) ∧ (∀ a ∈ s, ∀ b ∈ s, a ^^^ b ∈ s)

private def validRow (ws : List Word) : Bool :=
  decide (ws.length = 8 ∧ ws.Nodup) && ws.contains 0 &&
    ws.all (fun a => ws.contains (rotate a) && ws.all (fun b => ws.contains (a ^^^ b)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem candidateBlocks_all_valid (i : Fin 11) :
    (candidateBlocks i).all validRow = true := by
  fin_cases i <;> decide +kernel

private theorem validRow_good {ws : List Word} (h : validRow ws = true) :
    goodSpace ws.toFinset := by
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true] at h
  obtain ⟨⟨⟨hlen, hnodup⟩, hzero⟩, hclosure⟩ := h
  refine ⟨(List.toFinset_card_of_nodup hnodup).trans hlen, List.mem_toFinset.mpr hzero, ?_, ?_⟩
  · intro a ha
    exact List.mem_toFinset.mpr (hclosure a (List.mem_toFinset.mp ha)).1
  · intro a ha b hb
    exact List.mem_toFinset.mpr ((hclosure a (List.mem_toFinset.mp ha)).2 b (List.mem_toFinset.mp hb))

private theorem certified_good {s : Finset Word} (hs : s ∈ certifiedSpaces) : goodSpace s := by
  obtain ⟨ws, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hw
  exact validRow_good (List.all_eq_true.mp (candidateBlocks_all_valid i) ws hi)

private def signature (s : Finset Word) : ℕ := ∑ w ∈ s, (w.toNat + 1) ^ 3

private def signatures : Finset ℕ := (candidates.map signature).toFinset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem sorted_signatures : (candidates.map signature).SortedLT := by
  decide +kernel

private theorem card_signatures : signatures.card = 330 := by
  have hnodup : (candidates.map signature).Nodup := sorted_signatures.pairwise.imp Nat.ne_of_lt
  rw [signatures, List.toFinset_card_of_nodup hnodup]
  decide +kernel

private theorem card_certifiedSpaces : 330 ≤ certifiedSpaces.card := by
  have he : signatures = certifiedSpaces.image signature := by
    ext k
    simp only [signatures, certifiedSpaces, List.mem_toFinset, List.mem_map, Finset.mem_image]
  rw [← card_signatures, he]
  exact Finset.card_image_le

private def dualSpace (s : Finset Word) (hs : goodSpace s) : Submodule (ZMod 2) V' where
  carrier := {f | ∃ w ∈ s, toDualVector w = f}
  zero_mem' := ⟨0, hs.2.1, toDualVector_zero⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a ^^^ b, hs.2.2.2 a ha b hb, toDualVector_xor a b⟩
  smul_mem' := by
    intro r f hf
    fin_cases r
    · change ∃ w ∈ s, toDualVector w = (0 : ZMod 2) • f
      rw [zero_smul]
      exact ⟨0, hs.2.1, toDualVector_zero⟩
    · change ∃ w ∈ s, toDualVector w = (1 : ZMod 2) • f
      rw [one_smul]
      exact hf

private theorem dualSpace_finrank (s : Finset Word) (hs : goodSpace s) :
    Module.finrank (ZMod 2) (dualSpace s hs) = 3 := by
  classical
  let e : s ≃ dualSpace s hs := Equiv.ofBijective
    (fun w => ⟨toDualVector w.val, w.val, w.property, rfl⟩)
    ⟨fun _ _ h => Subtype.ext (toDualVector_injective
      (congrArg (fun f : dualSpace s hs => (f : V')) h)), by
      rintro ⟨_, w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩⟩
  have h := Nat.card_congr e
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hs.1,
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at h
  exact (Nat.pow_right_injective (by decide : 1 < 2) h).symm

private noncomputable def invariantSpace (s : certifiedSpaces) :
    InvariantSubspace (Q.toLinearMap - LinearMap.id).dualMap 3 := by
  have hs := certified_good s.property
  refine ⟨dualSpace s.val hs, dualSpace_finrank _ _, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨w, hw, rfl⟩ := hf
  have he : (Q.toLinearMap - LinearMap.id).dualMap (toDualVector w) =
      Q.toLinearMap.dualMap (toDualVector w) - toDualVector w := by
    apply LinearMap.ext
    intro v
    change (toDualVector w) (Q v - v) = (toDualVector w) (Q v) - (toDualVector w) v
    exact map_sub _ _ _
  rw [he]
  apply Submodule.sub_mem
  · rw [toDualVector_rotate]
    exact ⟨rotate w, hs.2.2.1 w hw, rfl⟩
  · exact ⟨w, hw, rfl⟩

private theorem invariantSpace_injective : Function.Injective invariantSpace := by
  intro s t h
  have he := congrArg Subtype.val h
  apply Subtype.ext
  ext w
  have hm (u : certifiedSpaces) : w ∈ u.val ↔ toDualVector w ∈ (invariantSpace u).val := by
    change w ∈ u.val ↔ ∃ v ∈ u.val, toDualVector v = toDualVector w
    constructor
    · intro hw
      exact ⟨w, hw, rfl⟩
    · rintro ⟨v, hv, hvw⟩
      exact toDualVector_injective hvw ▸ hv
  rw [hm s, hm t, he]

/-- The coordinate three-cycle fixes at least 330 quadratic kernels of codimension three. -/
theorem three_hundred_thirty_le_cycleThree_invariantQuadraticKernel :
    330 ≤ Nat.card (InvariantQuadraticKernel 4 3 (binaryPermAut binaryCycleThreeFour)) := by
  classical
  let : Finite V' := Finite.of_injective (fun f : V' => (f : V → ZMod 2))
    DFunLike.coe_injective
  let : Finite (Submodule (ZMod 2) V') :=
    Finite.of_injective (fun S : Submodule (ZMod 2) V' => (S : Set V')) SetLike.coe_injective
  have h := Nat.card_le_card_of_injective invariantSpace invariantSpace_injective
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact card_certifiedSpaces.trans
    (h.trans (card_invariantDualSubspace_le_quadraticKernel 4 3 _))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.three_hundred_thirty_le_cycleThree_invariantQuadraticKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.three_hundred_thirty_le_cycleThree_invariantQuadraticKernel
