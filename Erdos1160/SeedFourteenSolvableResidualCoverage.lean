module

public import Erdos1160.SeedFourteenPrimeResidualCoverage
public import Erdos1160.SeedFourteenSolvableChiefBounds12
public import Erdos1160.CumulativeFourteenStructuralResidual
import all Erdos1160.CumulativeFourteenStructuralResidual
import all Erdos1160.SolvableChiefCostCertificate

public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

@[expose] noncomputable def solvableResidualOrders : Finset ℕ :=
  {8704, 8748, 8960, 9216, 10240, 10752, 11264, 11520, 12288, 12544, 12800, 13122, 13312, 13824, 14080, 14336, 15360, 15625, 15872, 16128}

private def rowAdmissible (n : ℕ) : Prop :=
  n ∈ solvableResidualOrders ∨ solvableCost n ≤ solvableThreshold n

private theorem rowAdmissible_of_cost {n z : ℕ} (h : SeedThirteen.ChiefCostBound n z)
    (hz : z ≤ solvableThreshold n) : rowAdmissible n :=
  Or.inr ((h 14).trans hz)

private def slice0 : List ℕ := [8214, 8232, 8250, 8262, 8280, 8281, 8288, 8316, 8320, 8325, 8330, 8360, 8400, 8405, 8410, 8424]

private theorem slice0_admissible : ∀ n ∈ slice0, rowAdmissible n := by
  intro n h
  simp only [slice0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound8214 (by decide)
  · exact rowAdmissible_of_cost chiefBound8232 (by decide)
  · exact rowAdmissible_of_cost chiefBound8250 (by decide)
  · exact rowAdmissible_of_cost chiefBound8262 (by decide)
  · exact rowAdmissible_of_cost chiefBound8280 (by decide)
  · exact rowAdmissible_of_cost chiefBound8281 (by decide)
  · exact rowAdmissible_of_cost chiefBound8288 (by decide)
  · exact rowAdmissible_of_cost chiefBound8316 (by decide)
  · exact rowAdmissible_of_cost chiefBound8320 (by decide)
  · exact rowAdmissible_of_cost chiefBound8325 (by decide)
  · exact rowAdmissible_of_cost chiefBound8330 (by decide)
  · exact rowAdmissible_of_cost chiefBound8360 (by decide)
  · exact rowAdmissible_of_cost chiefBound8400 (by decide)
  · exact rowAdmissible_of_cost chiefBound8405 (by decide)
  · exact rowAdmissible_of_cost chiefBound8410 (by decide)
  · exact rowAdmissible_of_cost chiefBound8424 (by decide)

private def slice1 : List ℕ := [8427, 8448, 8450, 8464, 8470, 8480, 8505, 8568, 8575, 8580, 8586, 8610, 8624, 8640, 8649, 8664]

private theorem slice1_admissible : ∀ n ∈ slice1, rowAdmissible n := by
  intro n h
  simp only [slice1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound8427 (by decide)
  · exact rowAdmissible_of_cost chiefBound8448 (by decide)
  · exact rowAdmissible_of_cost chiefBound8450 (by decide)
  · exact rowAdmissible_of_cost chiefBound8464 (by decide)
  · exact rowAdmissible_of_cost chiefBound8470 (by decide)
  · exact rowAdmissible_of_cost chiefBound8480 (by decide)
  · exact rowAdmissible_of_cost chiefBound8505 (by decide)
  · exact rowAdmissible_of_cost chiefBound8568 (by decide)
  · exact rowAdmissible_of_cost chiefBound8575 (by decide)
  · exact rowAdmissible_of_cost chiefBound8580 (by decide)
  · exact rowAdmissible_of_cost chiefBound8586 (by decide)
  · exact rowAdmissible_of_cost chiefBound8610 (by decide)
  · exact rowAdmissible_of_cost chiefBound8624 (by decide)
  · exact rowAdmissible_of_cost chiefBound8640 (by decide)
  · exact rowAdmissible_of_cost chiefBound8649 (by decide)
  · exact rowAdmissible_of_cost chiefBound8664 (by decide)

private def slice2 : List ℕ := [8670, 8680, 8700, 8704, 8712, 8721, 8736, 8748, 8750, 8775, 8778, 8788, 8800, 8820, 8832, 8836]

private theorem slice2_admissible : ∀ n ∈ slice2, rowAdmissible n := by
  intro n h
  simp only [slice2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound8670 (by decide)
  · exact rowAdmissible_of_cost chiefBound8680 (by decide)
  · exact rowAdmissible_of_cost chiefBound8700 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound8712 (by decide)
  · exact rowAdmissible_of_cost chiefBound8721 (by decide)
  · exact rowAdmissible_of_cost chiefBound8736 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound8750 (by decide)
  · exact rowAdmissible_of_cost chiefBound8775 (by decide)
  · exact rowAdmissible_of_cost chiefBound8778 (by decide)
  · exact rowAdmissible_of_cost chiefBound8788 (by decide)
  · exact rowAdmissible_of_cost chiefBound8800 (by decide)
  · exact rowAdmissible_of_cost chiefBound8820 (by decide)
  · exact rowAdmissible_of_cost chiefBound8832 (by decide)
  · exact rowAdmissible_of_cost chiefBound8836 (by decide)

private def slice3 : List ℕ := [8840, 8883, 8910, 8918, 8925, 8928, 8960, 8976, 8978, 9000, 9016, 9024, 9025, 9045, 9072, 9075]

private theorem slice3_admissible : ∀ n ∈ slice3, rowAdmissible n := by
  intro n h
  simp only [slice3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound8840 (by decide)
  · exact rowAdmissible_of_cost chiefBound8883 (by decide)
  · exact rowAdmissible_of_cost chiefBound8910 (by decide)
  · exact rowAdmissible_of_cost chiefBound8918 (by decide)
  · exact rowAdmissible_of_cost chiefBound8925 (by decide)
  · exact rowAdmissible_of_cost chiefBound8928 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound8976 (by decide)
  · exact rowAdmissible_of_cost chiefBound8978 (by decide)
  · exact rowAdmissible_of_cost chiefBound9000 (by decide)
  · exact rowAdmissible_of_cost chiefBound9016 (by decide)
  · exact rowAdmissible_of_cost chiefBound9024 (by decide)
  · exact rowAdmissible_of_cost chiefBound9025 (by decide)
  · exact rowAdmissible_of_cost chiefBound9045 (by decide)
  · exact rowAdmissible_of_cost chiefBound9072 (by decide)
  · exact rowAdmissible_of_cost chiefBound9075 (by decide)

private def slice4 : List ℕ := [9100, 9120, 9126, 9180, 9216, 9240, 9248, 9261, 9280, 9282, 9288, 9317, 9360, 9375, 9384, 9405]

private theorem slice4_admissible : ∀ n ∈ slice4, rowAdmissible n := by
  intro n h
  simp only [slice4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound9100 (by decide)
  · exact rowAdmissible_of_cost chiefBound9120 (by decide)
  · exact rowAdmissible_of_cost chiefBound9126 (by decide)
  · exact rowAdmissible_of_cost chiefBound9180 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound9240 (by decide)
  · exact rowAdmissible_of_cost chiefBound9248 (by decide)
  · exact rowAdmissible_of_cost chiefBound9261 (by decide)
  · exact rowAdmissible_of_cost chiefBound9280 (by decide)
  · exact rowAdmissible_of_cost chiefBound9282 (by decide)
  · exact rowAdmissible_of_cost chiefBound9288 (by decide)
  · exact rowAdmissible_of_cost chiefBound9317 (by decide)
  · exact rowAdmissible_of_cost chiefBound9360 (by decide)
  · exact rowAdmissible_of_cost chiefBound9375 (by decide)
  · exact rowAdmissible_of_cost chiefBound9384 (by decide)
  · exact rowAdmissible_of_cost chiefBound9405 (by decide)

private def slice5 : List ℕ := [9408, 9409, 9438, 9450, 9460, 9464, 9477, 9500, 9504, 9506, 9520, 9522, 9555, 9568, 9570, 9600]

private theorem slice5_admissible : ∀ n ∈ slice5, rowAdmissible n := by
  intro n h
  simp only [slice5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound9408 (by decide)
  · exact rowAdmissible_of_cost chiefBound9409 (by decide)
  · exact rowAdmissible_of_cost chiefBound9438 (by decide)
  · exact rowAdmissible_of_cost chiefBound9450 (by decide)
  · exact rowAdmissible_of_cost chiefBound9460 (by decide)
  · exact rowAdmissible_of_cost chiefBound9464 (by decide)
  · exact rowAdmissible_of_cost chiefBound9477 (by decide)
  · exact rowAdmissible_of_cost chiefBound9500 (by decide)
  · exact rowAdmissible_of_cost chiefBound9504 (by decide)
  · exact rowAdmissible_of_cost chiefBound9506 (by decide)
  · exact rowAdmissible_of_cost chiefBound9520 (by decide)
  · exact rowAdmissible_of_cost chiefBound9522 (by decide)
  · exact rowAdmissible_of_cost chiefBound9555 (by decide)
  · exact rowAdmissible_of_cost chiefBound9568 (by decide)
  · exact rowAdmissible_of_cost chiefBound9570 (by decide)
  · exact rowAdmissible_of_cost chiefBound9600 (by decide)

private def slice6 : List ℕ := [9604, 9610, 9633, 9660, 9672, 9680, 9702, 9720, 9747, 9765, 9792, 9800, 9801, 9826, 9828, 9856]

private theorem slice6_admissible : ∀ n ∈ slice6, rowAdmissible n := by
  intro n h
  simp only [slice6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound9604 (by decide)
  · exact rowAdmissible_of_cost chiefBound9610 (by decide)
  · exact rowAdmissible_of_cost chiefBound9633 (by decide)
  · exact rowAdmissible_of_cost chiefBound9660 (by decide)
  · exact rowAdmissible_of_cost chiefBound9672 (by decide)
  · exact rowAdmissible_of_cost chiefBound9680 (by decide)
  · exact rowAdmissible_of_cost chiefBound9702 (by decide)
  · exact rowAdmissible_of_cost chiefBound9720 (by decide)
  · exact rowAdmissible_of_cost chiefBound9747 (by decide)
  · exact rowAdmissible_of_cost chiefBound9765 (by decide)
  · exact rowAdmissible_of_cost chiefBound9792 (by decide)
  · exact rowAdmissible_of_cost chiefBound9800 (by decide)
  · exact rowAdmissible_of_cost chiefBound9801 (by decide)
  · exact rowAdmissible_of_cost chiefBound9826 (by decide)
  · exact rowAdmissible_of_cost chiefBound9828 (by decide)
  · exact rowAdmissible_of_cost chiefBound9856 (by decide)

private def slice7 : List ℕ := [9880, 9900, 9920, 9936, 9984, 10000, 10080, 10082, 10086, 10092, 10098, 10108, 10125, 10140, 10150, 10164]

private theorem slice7_admissible : ∀ n ∈ slice7, rowAdmissible n := by
  intro n h
  simp only [slice7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound9880 (by decide)
  · exact rowAdmissible_of_cost chiefBound9900 (by decide)
  · exact rowAdmissible_of_cost chiefBound9920 (by decide)
  · exact rowAdmissible_of_cost chiefBound9936 (by decide)
  · exact rowAdmissible_of_cost chiefBound9984 (by decide)
  · exact rowAdmissible_of_cost chiefBound10000 (by decide)
  · exact rowAdmissible_of_cost chiefBound10080 (by decide)
  · exact rowAdmissible_of_cost chiefBound10082 (by decide)
  · exact rowAdmissible_of_cost chiefBound10086 (by decide)
  · exact rowAdmissible_of_cost chiefBound10092 (by decide)
  · exact rowAdmissible_of_cost chiefBound10098 (by decide)
  · exact rowAdmissible_of_cost chiefBound10108 (by decide)
  · exact rowAdmissible_of_cost chiefBound10125 (by decide)
  · exact rowAdmissible_of_cost chiefBound10140 (by decide)
  · exact rowAdmissible_of_cost chiefBound10150 (by decide)
  · exact rowAdmissible_of_cost chiefBound10164 (by decide)

private def slice8 : List ℕ := [10179, 10192, 10200, 10201, 10206, 10208, 10224, 10240, 10241, 10260, 10290, 10296, 10332, 10368, 10374, 10395]

private theorem slice8_admissible : ∀ n ∈ slice8, rowAdmissible n := by
  intro n h
  simp only [slice8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound10179 (by decide)
  · exact rowAdmissible_of_cost chiefBound10192 (by decide)
  · exact rowAdmissible_of_cost chiefBound10200 (by decide)
  · exact rowAdmissible_of_cost chiefBound10201 (by decide)
  · exact rowAdmissible_of_cost chiefBound10206 (by decide)
  · exact rowAdmissible_of_cost chiefBound10208 (by decide)
  · exact rowAdmissible_of_cost chiefBound10224 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound10241 (by decide)
  · exact rowAdmissible_of_cost chiefBound10260 (by decide)
  · exact rowAdmissible_of_cost chiefBound10290 (by decide)
  · exact rowAdmissible_of_cost chiefBound10296 (by decide)
  · exact rowAdmissible_of_cost chiefBound10332 (by decide)
  · exact rowAdmissible_of_cost chiefBound10368 (by decide)
  · exact rowAdmissible_of_cost chiefBound10374 (by decide)
  · exact rowAdmissible_of_cost chiefBound10395 (by decide)

private def slice9 : List ℕ := [10400, 10404, 10440, 10443, 10472, 10488, 10500, 10530, 10560, 10580, 10584, 10609, 10620, 10626, 10640, 10647]

private theorem slice9_admissible : ∀ n ∈ slice9, rowAdmissible n := by
  intro n h
  simp only [slice9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound10400 (by decide)
  · exact rowAdmissible_of_cost chiefBound10404 (by decide)
  · exact rowAdmissible_of_cost chiefBound10440 (by decide)
  · exact rowAdmissible_of_cost chiefBound10443 (by decide)
  · exact rowAdmissible_of_cost chiefBound10472 (by decide)
  · exact rowAdmissible_of_cost chiefBound10488 (by decide)
  · exact rowAdmissible_of_cost chiefBound10500 (by decide)
  · exact rowAdmissible_of_cost chiefBound10530 (by decide)
  · exact rowAdmissible_of_cost chiefBound10560 (by decide)
  · exact rowAdmissible_of_cost chiefBound10580 (by decide)
  · exact rowAdmissible_of_cost chiefBound10584 (by decide)
  · exact rowAdmissible_of_cost chiefBound10609 (by decide)
  · exact rowAdmissible_of_cost chiefBound10620 (by decide)
  · exact rowAdmissible_of_cost chiefBound10626 (by decide)
  · exact rowAdmissible_of_cost chiefBound10640 (by decide)
  · exact rowAdmissible_of_cost chiefBound10647 (by decide)

private def slice10 : List ℕ := [10648, 10658, 10692, 10710, 10731, 10752, 10780, 10800, 10816, 10830, 10890, 10912, 10920, 10935, 10944, 10952]

private theorem slice10_admissible : ∀ n ∈ slice10, rowAdmissible n := by
  intro n h
  simp only [slice10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound10648 (by decide)
  · exact rowAdmissible_of_cost chiefBound10658 (by decide)
  · exact rowAdmissible_of_cost chiefBound10692 (by decide)
  · exact rowAdmissible_of_cost chiefBound10710 (by decide)
  · exact rowAdmissible_of_cost chiefBound10731 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound10780 (by decide)
  · exact rowAdmissible_of_cost chiefBound10800 (by decide)
  · exact rowAdmissible_of_cost chiefBound10816 (by decide)
  · exact rowAdmissible_of_cost chiefBound10830 (by decide)
  · exact rowAdmissible_of_cost chiefBound10890 (by decide)
  · exact rowAdmissible_of_cost chiefBound10912 (by decide)
  · exact rowAdmissible_of_cost chiefBound10920 (by decide)
  · exact rowAdmissible_of_cost chiefBound10935 (by decide)
  · exact rowAdmissible_of_cost chiefBound10944 (by decide)
  · exact rowAdmissible_of_cost chiefBound10952 (by decide)

private def slice11 : List ℕ := [10962, 10976, 10985, 10989, 11000, 11016, 11025, 11040, 11045, 11088, 11094, 11100, 11132, 11154, 11163, 11178]

private theorem slice11_admissible : ∀ n ∈ slice11, rowAdmissible n := by
  intro n h
  simp only [slice11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound10962 (by decide)
  · exact rowAdmissible_of_cost chiefBound10976 (by decide)
  · exact rowAdmissible_of_cost chiefBound10985 (by decide)
  · exact rowAdmissible_of_cost chiefBound10989 (by decide)
  · exact rowAdmissible_of_cost chiefBound11000 (by decide)
  · exact rowAdmissible_of_cost chiefBound11016 (by decide)
  · exact rowAdmissible_of_cost chiefBound11025 (by decide)
  · exact rowAdmissible_of_cost chiefBound11040 (by decide)
  · exact rowAdmissible_of_cost chiefBound11045 (by decide)
  · exact rowAdmissible_of_cost chiefBound11088 (by decide)
  · exact rowAdmissible_of_cost chiefBound11094 (by decide)
  · exact rowAdmissible_of_cost chiefBound11100 (by decide)
  · exact rowAdmissible_of_cost chiefBound11132 (by decide)
  · exact rowAdmissible_of_cost chiefBound11154 (by decide)
  · exact rowAdmissible_of_cost chiefBound11163 (by decide)
  · exact rowAdmissible_of_cost chiefBound11178 (by decide)

private def slice12 : List ℕ := [11180, 11200, 11232, 11236, 11250, 11264, 11270, 11280, 11340, 11352, 11400, 11448, 11449, 11466, 11492, 11520]

private theorem slice12_admissible : ∀ n ∈ slice12, rowAdmissible n := by
  intro n h
  simp only [slice12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound11180 (by decide)
  · exact rowAdmissible_of_cost chiefBound11200 (by decide)
  · exact rowAdmissible_of_cost chiefBound11232 (by decide)
  · exact rowAdmissible_of_cost chiefBound11236 (by decide)
  · exact rowAdmissible_of_cost chiefBound11250 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound11270 (by decide)
  · exact rowAdmissible_of_cost chiefBound11280 (by decide)
  · exact rowAdmissible_of_cost chiefBound11340 (by decide)
  · exact rowAdmissible_of_cost chiefBound11352 (by decide)
  · exact rowAdmissible_of_cost chiefBound11400 (by decide)
  · exact rowAdmissible_of_cost chiefBound11448 (by decide)
  · exact rowAdmissible_of_cost chiefBound11449 (by decide)
  · exact rowAdmissible_of_cost chiefBound11466 (by decide)
  · exact rowAdmissible_of_cost chiefBound11492 (by decide)
  · exact Or.inl (by decide)

private def slice13 : List ℕ := [11532, 11550, 11552, 11556, 11560, 11592, 11594, 11616, 11625, 11628, 11638, 11648, 11661, 11664, 11700, 11704]

private theorem slice13_admissible : ∀ n ∈ slice13, rowAdmissible n := by
  intro n h
  simp only [slice13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound11532 (by decide)
  · exact rowAdmissible_of_cost chiefBound11550 (by decide)
  · exact rowAdmissible_of_cost chiefBound11552 (by decide)
  · exact rowAdmissible_of_cost chiefBound11556 (by decide)
  · exact rowAdmissible_of_cost chiefBound11560 (by decide)
  · exact rowAdmissible_of_cost chiefBound11592 (by decide)
  · exact rowAdmissible_of_cost chiefBound11594 (by decide)
  · exact rowAdmissible_of_cost chiefBound11616 (by decide)
  · exact rowAdmissible_of_cost chiefBound11625 (by decide)
  · exact rowAdmissible_of_cost chiefBound11628 (by decide)
  · exact rowAdmissible_of_cost chiefBound11638 (by decide)
  · exact rowAdmissible_of_cost chiefBound11648 (by decide)
  · exact rowAdmissible_of_cost chiefBound11661 (by decide)
  · exact rowAdmissible_of_cost chiefBound11664 (by decide)
  · exact rowAdmissible_of_cost chiefBound11700 (by decide)
  · exact rowAdmissible_of_cost chiefBound11704 (by decide)

private def slice14 : List ℕ := [11718, 11760, 11767, 11774, 11808, 11830, 11856, 11858, 11880, 11881, 11900, 11904, 11907, 11934, 11970, 11979]

private theorem slice14_admissible : ∀ n ∈ slice14, rowAdmissible n := by
  intro n h
  simp only [slice14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound11718 (by decide)
  · exact rowAdmissible_of_cost chiefBound11760 (by decide)
  · exact rowAdmissible_of_cost chiefBound11767 (by decide)
  · exact rowAdmissible_of_cost chiefBound11774 (by decide)
  · exact rowAdmissible_of_cost chiefBound11808 (by decide)
  · exact rowAdmissible_of_cost chiefBound11830 (by decide)
  · exact rowAdmissible_of_cost chiefBound11856 (by decide)
  · exact rowAdmissible_of_cost chiefBound11858 (by decide)
  · exact rowAdmissible_of_cost chiefBound11880 (by decide)
  · exact rowAdmissible_of_cost chiefBound11881 (by decide)
  · exact rowAdmissible_of_cost chiefBound11900 (by decide)
  · exact rowAdmissible_of_cost chiefBound11904 (by decide)
  · exact rowAdmissible_of_cost chiefBound11907 (by decide)
  · exact rowAdmissible_of_cost chiefBound11934 (by decide)
  · exact rowAdmissible_of_cost chiefBound11970 (by decide)
  · exact rowAdmissible_of_cost chiefBound11979 (by decide)

private def slice15 : List ℕ := [11990, 12000, 12005, 12012, 12054, 12096, 12100, 12144, 12150, 12160, 12167, 12168, 12180, 12240, 12250, 12285]

private theorem slice15_admissible : ∀ n ∈ slice15, rowAdmissible n := by
  intro n h
  simp only [slice15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound11990 (by decide)
  · exact rowAdmissible_of_cost chiefBound12000 (by decide)
  · exact rowAdmissible_of_cost chiefBound12005 (by decide)
  · exact rowAdmissible_of_cost chiefBound12012 (by decide)
  · exact rowAdmissible_of_cost chiefBound12054 (by decide)
  · exact rowAdmissible_of_cost chiefBound12096 (by decide)
  · exact rowAdmissible_of_cost chiefBound12100 (by decide)
  · exact rowAdmissible_of_cost chiefBound12144 (by decide)
  · exact rowAdmissible_of_cost chiefBound12150 (by decide)
  · exact rowAdmissible_of_cost chiefBound12160 (by decide)
  · exact rowAdmissible_of_cost chiefBound12167 (by decide)
  · exact rowAdmissible_of_cost chiefBound12168 (by decide)
  · exact rowAdmissible_of_cost chiefBound12180 (by decide)
  · exact rowAdmissible_of_cost chiefBound12240 (by decide)
  · exact rowAdmissible_of_cost chiefBound12250 (by decide)
  · exact rowAdmissible_of_cost chiefBound12285 (by decide)

private def slice16 : List ℕ := [12288, 12312, 12320, 12321, 12348, 12375, 12376, 12432, 12474, 12480, 12482, 12495, 12500, 12540, 12544, 12600]

private theorem slice16_admissible : ∀ n ∈ slice16, rowAdmissible n := by
  intro n h
  simp only [slice16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound12312 (by decide)
  · exact rowAdmissible_of_cost chiefBound12320 (by decide)
  · exact rowAdmissible_of_cost chiefBound12321 (by decide)
  · exact rowAdmissible_of_cost chiefBound12348 (by decide)
  · exact rowAdmissible_of_cost chiefBound12375 (by decide)
  · exact rowAdmissible_of_cost chiefBound12376 (by decide)
  · exact rowAdmissible_of_cost chiefBound12432 (by decide)
  · exact rowAdmissible_of_cost chiefBound12474 (by decide)
  · exact rowAdmissible_of_cost chiefBound12480 (by decide)
  · exact rowAdmissible_of_cost chiefBound12482 (by decide)
  · exact rowAdmissible_of_cost chiefBound12495 (by decide)
  · exact rowAdmissible_of_cost chiefBound12500 (by decide)
  · exact rowAdmissible_of_cost chiefBound12540 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound12600 (by decide)

private def slice17 : List ℕ := [12615, 12636, 12640, 12654, 12672, 12675, 12696, 12705, 12716, 12740, 12750, 12760, 12768, 12769, 12800, 12852]

private theorem slice17_admissible : ∀ n ∈ slice17, rowAdmissible n := by
  intro n h
  simp only [slice17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound12615 (by decide)
  · exact rowAdmissible_of_cost chiefBound12636 (by decide)
  · exact rowAdmissible_of_cost chiefBound12640 (by decide)
  · exact rowAdmissible_of_cost chiefBound12654 (by decide)
  · exact rowAdmissible_of_cost chiefBound12672 (by decide)
  · exact rowAdmissible_of_cost chiefBound12675 (by decide)
  · exact rowAdmissible_of_cost chiefBound12696 (by decide)
  · exact rowAdmissible_of_cost chiefBound12705 (by decide)
  · exact rowAdmissible_of_cost chiefBound12716 (by decide)
  · exact rowAdmissible_of_cost chiefBound12740 (by decide)
  · exact rowAdmissible_of_cost chiefBound12750 (by decide)
  · exact rowAdmissible_of_cost chiefBound12760 (by decide)
  · exact rowAdmissible_of_cost chiefBound12768 (by decide)
  · exact rowAdmissible_of_cost chiefBound12769 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound12852 (by decide)

private def slice18 : List ℕ := [12870, 12880, 12896, 12936, 12943, 12960, 12996, 13000, 13005, 13034, 13050, 13056, 13068, 13090, 13104, 13122]

private theorem slice18_admissible : ∀ n ∈ slice18, rowAdmissible n := by
  intro n h
  simp only [slice18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound12870 (by decide)
  · exact rowAdmissible_of_cost chiefBound12880 (by decide)
  · exact rowAdmissible_of_cost chiefBound12896 (by decide)
  · exact rowAdmissible_of_cost chiefBound12936 (by decide)
  · exact rowAdmissible_of_cost chiefBound12943 (by decide)
  · exact rowAdmissible_of_cost chiefBound12960 (by decide)
  · exact rowAdmissible_of_cost chiefBound12996 (by decide)
  · exact rowAdmissible_of_cost chiefBound13000 (by decide)
  · exact rowAdmissible_of_cost chiefBound13005 (by decide)
  · exact rowAdmissible_of_cost chiefBound13034 (by decide)
  · exact rowAdmissible_of_cost chiefBound13050 (by decide)
  · exact rowAdmissible_of_cost chiefBound13056 (by decide)
  · exact rowAdmissible_of_cost chiefBound13068 (by decide)
  · exact rowAdmissible_of_cost chiefBound13090 (by decide)
  · exact rowAdmissible_of_cost chiefBound13104 (by decide)
  · exact Or.inl (by decide)

private def slice19 : List ℕ := [13125, 13167, 13182, 13200, 13225, 13230, 13248, 13254, 13260, 13300, 13310, 13312, 13328, 13338, 13365, 13440]

private theorem slice19_admissible : ∀ n ∈ slice19, rowAdmissible n := by
  intro n h
  simp only [slice19, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound13125 (by decide)
  · exact rowAdmissible_of_cost chiefBound13167 (by decide)
  · exact rowAdmissible_of_cost chiefBound13182 (by decide)
  · exact rowAdmissible_of_cost chiefBound13200 (by decide)
  · exact rowAdmissible_of_cost chiefBound13225 (by decide)
  · exact rowAdmissible_of_cost chiefBound13230 (by decide)
  · exact rowAdmissible_of_cost chiefBound13248 (by decide)
  · exact rowAdmissible_of_cost chiefBound13254 (by decide)
  · exact rowAdmissible_of_cost chiefBound13260 (by decide)
  · exact rowAdmissible_of_cost chiefBound13300 (by decide)
  · exact rowAdmissible_of_cost chiefBound13310 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound13328 (by decide)
  · exact rowAdmissible_of_cost chiefBound13338 (by decide)
  · exact rowAdmissible_of_cost chiefBound13365 (by decide)
  · exact rowAdmissible_of_cost chiefBound13440 (by decide)

private def slice20 : List ℕ := [13448, 13456, 13464, 13467, 13485, 13500, 13520, 13536, 13552, 13572, 13600, 13608, 13650, 13671, 13680, 13689]

private theorem slice20_admissible : ∀ n ∈ slice20, rowAdmissible n := by
  intro n h
  simp only [slice20, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound13448 (by decide)
  · exact rowAdmissible_of_cost chiefBound13456 (by decide)
  · exact rowAdmissible_of_cost chiefBound13464 (by decide)
  · exact rowAdmissible_of_cost chiefBound13467 (by decide)
  · exact rowAdmissible_of_cost chiefBound13485 (by decide)
  · exact rowAdmissible_of_cost chiefBound13500 (by decide)
  · exact rowAdmissible_of_cost chiefBound13520 (by decide)
  · exact rowAdmissible_of_cost chiefBound13536 (by decide)
  · exact rowAdmissible_of_cost chiefBound13552 (by decide)
  · exact rowAdmissible_of_cost chiefBound13572 (by decide)
  · exact rowAdmissible_of_cost chiefBound13600 (by decide)
  · exact rowAdmissible_of_cost chiefBound13608 (by decide)
  · exact rowAdmissible_of_cost chiefBound13650 (by decide)
  · exact rowAdmissible_of_cost chiefBound13671 (by decide)
  · exact rowAdmissible_of_cost chiefBound13680 (by decide)
  · exact rowAdmissible_of_cost chiefBound13689 (by decide)

private def slice21 : List ℕ := [13690, 13718, 13720, 13728, 13770, 13776, 13778, 13800, 13824, 13860, 13872, 13875, 13888, 13920, 13924, 13944]

private theorem slice21_admissible : ∀ n ∈ slice21, rowAdmissible n := by
  intro n h
  simp only [slice21, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound13690 (by decide)
  · exact rowAdmissible_of_cost chiefBound13718 (by decide)
  · exact rowAdmissible_of_cost chiefBound13720 (by decide)
  · exact rowAdmissible_of_cost chiefBound13728 (by decide)
  · exact rowAdmissible_of_cost chiefBound13770 (by decide)
  · exact rowAdmissible_of_cost chiefBound13776 (by decide)
  · exact rowAdmissible_of_cost chiefBound13778 (by decide)
  · exact rowAdmissible_of_cost chiefBound13800 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound13860 (by decide)
  · exact rowAdmissible_of_cost chiefBound13872 (by decide)
  · exact rowAdmissible_of_cost chiefBound13875 (by decide)
  · exact rowAdmissible_of_cost chiefBound13888 (by decide)
  · exact rowAdmissible_of_cost chiefBound13920 (by decide)
  · exact rowAdmissible_of_cost chiefBound13924 (by decide)
  · exact rowAdmissible_of_cost chiefBound13944 (by decide)

private def slice22 : List ℕ := [14000, 14040, 14045, 14060, 14080, 14098, 14112, 14160, 14161, 14175, 14196, 14256, 14280, 14283, 14310, 14336]

private theorem slice22_admissible : ∀ n ∈ slice22, rowAdmissible n := by
  intro n h
  simp only [slice22, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound14000 (by decide)
  · exact rowAdmissible_of_cost chiefBound14040 (by decide)
  · exact rowAdmissible_of_cost chiefBound14045 (by decide)
  · exact rowAdmissible_of_cost chiefBound14060 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound14098 (by decide)
  · exact rowAdmissible_of_cost chiefBound14112 (by decide)
  · exact rowAdmissible_of_cost chiefBound14160 (by decide)
  · exact rowAdmissible_of_cost chiefBound14161 (by decide)
  · exact rowAdmissible_of_cost chiefBound14175 (by decide)
  · exact rowAdmissible_of_cost chiefBound14196 (by decide)
  · exact rowAdmissible_of_cost chiefBound14256 (by decide)
  · exact rowAdmissible_of_cost chiefBound14280 (by decide)
  · exact rowAdmissible_of_cost chiefBound14283 (by decide)
  · exact rowAdmissible_of_cost chiefBound14310 (by decide)
  · exact Or.inl (by decide)

private def slice23 : List ℕ := [14352, 14400, 14406, 14415, 14440, 14450, 14490, 14520, 14535, 14553, 14560, 14580, 14592, 14630, 14641, 14688]

private theorem slice23_admissible : ∀ n ∈ slice23, rowAdmissible n := by
  intro n h
  simp only [slice23, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound14352 (by decide)
  · exact rowAdmissible_of_cost chiefBound14400 (by decide)
  · exact rowAdmissible_of_cost chiefBound14406 (by decide)
  · exact rowAdmissible_of_cost chiefBound14415 (by decide)
  · exact rowAdmissible_of_cost chiefBound14440 (by decide)
  · exact rowAdmissible_of_cost chiefBound14450 (by decide)
  · exact rowAdmissible_of_cost chiefBound14490 (by decide)
  · exact rowAdmissible_of_cost chiefBound14520 (by decide)
  · exact rowAdmissible_of_cost chiefBound14535 (by decide)
  · exact rowAdmissible_of_cost chiefBound14553 (by decide)
  · exact rowAdmissible_of_cost chiefBound14560 (by decide)
  · exact rowAdmissible_of_cost chiefBound14580 (by decide)
  · exact rowAdmissible_of_cost chiefBound14592 (by decide)
  · exact rowAdmissible_of_cost chiefBound14630 (by decide)
  · exact rowAdmissible_of_cost chiefBound14641 (by decide)
  · exact rowAdmissible_of_cost chiefBound14688 (by decide)

private def slice24 : List ℕ := [14700, 14739, 14742, 14784, 14790, 14792, 14812, 14835, 14850, 14875, 14880, 14884, 14904, 14945, 14976, 14994]

private theorem slice24_admissible : ∀ n ∈ slice24, rowAdmissible n := by
  intro n h
  simp only [slice24, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound14700 (by decide)
  · exact rowAdmissible_of_cost chiefBound14739 (by decide)
  · exact rowAdmissible_of_cost chiefBound14742 (by decide)
  · exact rowAdmissible_of_cost chiefBound14784 (by decide)
  · exact rowAdmissible_of_cost chiefBound14790 (by decide)
  · exact rowAdmissible_of_cost chiefBound14792 (by decide)
  · exact rowAdmissible_of_cost chiefBound14812 (by decide)
  · exact rowAdmissible_of_cost chiefBound14835 (by decide)
  · exact rowAdmissible_of_cost chiefBound14850 (by decide)
  · exact rowAdmissible_of_cost chiefBound14875 (by decide)
  · exact rowAdmissible_of_cost chiefBound14880 (by decide)
  · exact rowAdmissible_of_cost chiefBound14884 (by decide)
  · exact rowAdmissible_of_cost chiefBound14904 (by decide)
  · exact rowAdmissible_of_cost chiefBound14945 (by decide)
  · exact rowAdmissible_of_cost chiefBound14976 (by decide)
  · exact rowAdmissible_of_cost chiefBound14994 (by decide)

private def slice25 : List ℕ := [15000, 15015, 15096, 15120, 15123, 15125, 15129, 15136, 15138, 15162, 15200, 15210, 15225, 15246, 15288, 15300]

private theorem slice25_admissible : ∀ n ∈ slice25, rowAdmissible n := by
  intro n h
  simp only [slice25, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound15000 (by decide)
  · exact rowAdmissible_of_cost chiefBound15015 (by decide)
  · exact rowAdmissible_of_cost chiefBound15096 (by decide)
  · exact rowAdmissible_of_cost chiefBound15120 (by decide)
  · exact rowAdmissible_of_cost chiefBound15123 (by decide)
  · exact rowAdmissible_of_cost chiefBound15125 (by decide)
  · exact rowAdmissible_of_cost chiefBound15129 (by decide)
  · exact rowAdmissible_of_cost chiefBound15136 (by decide)
  · exact rowAdmissible_of_cost chiefBound15138 (by decide)
  · exact rowAdmissible_of_cost chiefBound15162 (by decide)
  · exact rowAdmissible_of_cost chiefBound15200 (by decide)
  · exact rowAdmissible_of_cost chiefBound15210 (by decide)
  · exact rowAdmissible_of_cost chiefBound15225 (by decide)
  · exact rowAdmissible_of_cost chiefBound15246 (by decide)
  · exact rowAdmissible_of_cost chiefBound15288 (by decide)
  · exact rowAdmissible_of_cost chiefBound15300 (by decide)

private def slice26 : List ℕ := [15309, 15312, 15336, 15360, 15376, 15379, 15400, 15435, 15444, 15456, 15463, 15470, 15488, 15498, 15500, 15510]

private theorem slice26_admissible : ∀ n ∈ slice26, rowAdmissible n := by
  intro n h
  simp only [slice26, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound15309 (by decide)
  · exact rowAdmissible_of_cost chiefBound15312 (by decide)
  · exact rowAdmissible_of_cost chiefBound15336 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound15376 (by decide)
  · exact rowAdmissible_of_cost chiefBound15379 (by decide)
  · exact rowAdmissible_of_cost chiefBound15400 (by decide)
  · exact rowAdmissible_of_cost chiefBound15435 (by decide)
  · exact rowAdmissible_of_cost chiefBound15444 (by decide)
  · exact rowAdmissible_of_cost chiefBound15456 (by decide)
  · exact rowAdmissible_of_cost chiefBound15463 (by decide)
  · exact rowAdmissible_of_cost chiefBound15470 (by decide)
  · exact rowAdmissible_of_cost chiefBound15488 (by decide)
  · exact rowAdmissible_of_cost chiefBound15498 (by decide)
  · exact rowAdmissible_of_cost chiefBound15500 (by decide)
  · exact rowAdmissible_of_cost chiefBound15510 (by decide)

private def slice27 : List ℕ := [15552, 15561, 15600, 15606, 15624, 15625, 15660, 15680, 15708, 15730, 15750, 15792, 15795, 15840, 15842, 15870]

private theorem slice27_admissible : ∀ n ∈ slice27, rowAdmissible n := by
  intro n h
  simp only [slice27, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound15552 (by decide)
  · exact rowAdmissible_of_cost chiefBound15561 (by decide)
  · exact rowAdmissible_of_cost chiefBound15600 (by decide)
  · exact rowAdmissible_of_cost chiefBound15606 (by decide)
  · exact rowAdmissible_of_cost chiefBound15624 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound15660 (by decide)
  · exact rowAdmissible_of_cost chiefBound15680 (by decide)
  · exact rowAdmissible_of_cost chiefBound15708 (by decide)
  · exact rowAdmissible_of_cost chiefBound15730 (by decide)
  · exact rowAdmissible_of_cost chiefBound15750 (by decide)
  · exact rowAdmissible_of_cost chiefBound15792 (by decide)
  · exact rowAdmissible_of_cost chiefBound15795 (by decide)
  · exact rowAdmissible_of_cost chiefBound15840 (by decide)
  · exact rowAdmissible_of_cost chiefBound15842 (by decide)
  · exact rowAdmissible_of_cost chiefBound15870 (by decide)

private def slice28 : List ℕ := [15872, 15876, 15912, 15939, 15960, 15972, 15987, 16000, 16008, 16016, 16020, 16038, 16065, 16093, 16100, 16128]

private theorem slice28_admissible : ∀ n ∈ slice28, rowAdmissible n := by
  intro n h
  simp only [slice28, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound15876 (by decide)
  · exact rowAdmissible_of_cost chiefBound15912 (by decide)
  · exact rowAdmissible_of_cost chiefBound15939 (by decide)
  · exact rowAdmissible_of_cost chiefBound15960 (by decide)
  · exact rowAdmissible_of_cost chiefBound15972 (by decide)
  · exact rowAdmissible_of_cost chiefBound15987 (by decide)
  · exact rowAdmissible_of_cost chiefBound16000 (by decide)
  · exact rowAdmissible_of_cost chiefBound16008 (by decide)
  · exact rowAdmissible_of_cost chiefBound16016 (by decide)
  · exact rowAdmissible_of_cost chiefBound16020 (by decide)
  · exact rowAdmissible_of_cost chiefBound16038 (by decide)
  · exact rowAdmissible_of_cost chiefBound16065 (by decide)
  · exact rowAdmissible_of_cost chiefBound16093 (by decide)
  · exact rowAdmissible_of_cost chiefBound16100 (by decide)
  · exact Or.inl (by decide)

private def slice29 : List ℕ := [16129, 16170, 16184, 16200, 16224, 16245, 16250, 16256, 16302, 16320, 16335, 16368, 16380]

private theorem slice29_admissible : ∀ n ∈ slice29, rowAdmissible n := by
  intro n h
  simp only [slice29, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound16129 (by decide)
  · exact rowAdmissible_of_cost chiefBound16170 (by decide)
  · exact rowAdmissible_of_cost chiefBound16184 (by decide)
  · exact rowAdmissible_of_cost chiefBound16200 (by decide)
  · exact rowAdmissible_of_cost chiefBound16224 (by decide)
  · exact rowAdmissible_of_cost chiefBound16245 (by decide)
  · exact rowAdmissible_of_cost chiefBound16250 (by decide)
  · exact rowAdmissible_of_cost chiefBound16256 (by decide)
  · exact rowAdmissible_of_cost chiefBound16302 (by decide)
  · exact rowAdmissible_of_cost chiefBound16320 (by decide)
  · exact rowAdmissible_of_cost chiefBound16335 (by decide)
  · exact rowAdmissible_of_cost chiefBound16368 (by decide)
  · exact rowAdmissible_of_cost chiefBound16380 (by decide)

private def slices : List (List ℕ) := [slice0, slice1, slice2, slice3, slice4, slice5, slice6, slice7, slice8, slice9, slice10, slice11, slice12, slice13, slice14, slice15, slice16, slice17, slice18, slice19, slice20, slice21, slice22, slice23, slice24, slice25, slice26, slice27, slice28, slice29]

theorem solvableResidual_subset_orders : solvableResidual ⊆ solvableResidualOrders := by
  intro n hn
  obtain ⟨hr, hexp⟩ := mem_filter.mp hn
  have hp := residual_subset_primeResidualOrders hr
  have hl : n ∈ primeResidualList := hp
  have he : primeResidualList = slices.flatten := by rfl
  obtain ⟨t, ht, hnt⟩ := List.mem_flatten.mp (he ▸ hl)
  have h : rowAdmissible n := by
    simp only [slices, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact slice0_admissible n hnt
    · exact slice1_admissible n hnt
    · exact slice2_admissible n hnt
    · exact slice3_admissible n hnt
    · exact slice4_admissible n hnt
    · exact slice5_admissible n hnt
    · exact slice6_admissible n hnt
    · exact slice7_admissible n hnt
    · exact slice8_admissible n hnt
    · exact slice9_admissible n hnt
    · exact slice10_admissible n hnt
    · exact slice11_admissible n hnt
    · exact slice12_admissible n hnt
    · exact slice13_admissible n hnt
    · exact slice14_admissible n hnt
    · exact slice15_admissible n hnt
    · exact slice16_admissible n hnt
    · exact slice17_admissible n hnt
    · exact slice18_admissible n hnt
    · exact slice19_admissible n hnt
    · exact slice20_admissible n hnt
    · exact slice21_admissible n hnt
    · exact slice22_admissible n hnt
    · exact slice23_admissible n hnt
    · exact slice24_admissible n hnt
    · exact slice25_admissible n hnt
    · exact slice26_admissible n hnt
    · exact slice27_admissible n hnt
    · exact slice28_admissible n hnt
    · exact slice29_admissible n hnt
  exact h.resolve_right (Nat.not_le_of_lt hexp)

end Erdos1160.SeedFourteen
