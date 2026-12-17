module

public import Erdos1160.PrimeResidualCoverageCompact
public import Erdos1160.SolvableChiefBounds15

public section

open Finset

set_option maxRecDepth 8192

namespace Erdos1160.SeedThirteen

private def rowAdmissible (n : ℕ) : Prop :=
  n ∈ solvableResidualOrders ∨ solvableCost n ≤ solvableThreshold n

private theorem rowAdmissible_of_cost {n z : ℕ} (h : ChiefCostBound n z)
    (hz : z ≤ solvableThreshold n) : rowAdmissible n :=
  Or.inr ((solvableCost_le_of_chiefCostBound h).trans hz)

private def slice0 : List ℕ := [4107, 4116, 4125, 4144, 4160, 4200, 4205, 4212, 4224, 4225, 4232, 4284, 4290, 4312, 4320, 4332]

private theorem slice0_admissible : ∀ n ∈ slice0, rowAdmissible n := by
  intro n h
  simp only [slice0, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound4107 (by decide)
  · exact rowAdmissible_of_cost chiefBound4116 (by decide)
  · exact rowAdmissible_of_cost chiefBound4125 (by decide)
  · exact rowAdmissible_of_cost chiefBound4144 (by decide)
  · exact rowAdmissible_of_cost chiefBound4160 (by decide)
  · exact rowAdmissible_of_cost chiefBound4200 (by decide)
  · exact rowAdmissible_of_cost chiefBound4205 (by decide)
  · exact rowAdmissible_of_cost chiefBound4212 (by decide)
  · exact rowAdmissible_of_cost chiefBound4224 (by decide)
  · exact rowAdmissible_of_cost chiefBound4225 (by decide)
  · exact rowAdmissible_of_cost chiefBound4232 (by decide)
  · exact rowAdmissible_of_cost chiefBound4284 (by decide)
  · exact rowAdmissible_of_cost chiefBound4290 (by decide)
  · exact rowAdmissible_of_cost chiefBound4312 (by decide)
  · exact rowAdmissible_of_cost chiefBound4320 (by decide)
  · exact rowAdmissible_of_cost chiefBound4332 (by decide)

private def slice1 : List ℕ := [4335, 4350, 4352, 4356, 4368, 4374, 4389, 4394, 4400, 4410, 4416, 4418, 4420, 4455, 4480, 4489]

private theorem slice1_admissible : ∀ n ∈ slice1, rowAdmissible n := by
  intro n h
  simp only [slice1, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound4335 (by decide)
  · exact rowAdmissible_of_cost chiefBound4350 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound4356 (by decide)
  · exact rowAdmissible_of_cost chiefBound4368 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound4389 (by decide)
  · exact rowAdmissible_of_cost chiefBound4394 (by decide)
  · exact rowAdmissible_of_cost chiefBound4400 (by decide)
  · exact rowAdmissible_of_cost chiefBound4410 (by decide)
  · exact rowAdmissible_of_cost chiefBound4416 (by decide)
  · exact rowAdmissible_of_cost chiefBound4418 (by decide)
  · exact rowAdmissible_of_cost chiefBound4420 (by decide)
  · exact rowAdmissible_of_cost chiefBound4455 (by decide)
  · exact rowAdmissible_of_cost chiefBound4480 (by decide)
  · exact rowAdmissible_of_cost chiefBound4489 (by decide)

private def slice2 : List ℕ := [4500, 4512, 4536, 4550, 4560, 4563, 4590, 4608, 4620, 4624, 4680, 4704, 4725, 4732, 4752, 4760]

private theorem slice2_admissible : ∀ n ∈ slice2, rowAdmissible n := by
  intro n h
  simp only [slice2, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound4500 (by decide)
  · exact rowAdmissible_of_cost chiefBound4512 (by decide)
  · exact rowAdmissible_of_cost chiefBound4536 (by decide)
  · exact rowAdmissible_of_cost chiefBound4550 (by decide)
  · exact rowAdmissible_of_cost chiefBound4560 (by decide)
  · exact rowAdmissible_of_cost chiefBound4563 (by decide)
  · exact rowAdmissible_of_cost chiefBound4590 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound4620 (by decide)
  · exact rowAdmissible_of_cost chiefBound4624 (by decide)
  · exact rowAdmissible_of_cost chiefBound4680 (by decide)
  · exact rowAdmissible_of_cost chiefBound4704 (by decide)
  · exact rowAdmissible_of_cost chiefBound4725 (by decide)
  · exact rowAdmissible_of_cost chiefBound4732 (by decide)
  · exact rowAdmissible_of_cost chiefBound4752 (by decide)
  · exact rowAdmissible_of_cost chiefBound4760 (by decide)

private def slice3 : List ℕ := [4761, 4784, 4800, 4802, 4805, 4830, 4840, 4851, 4860, 4896, 4900, 4913, 4914, 4928, 4950, 4960]

private theorem slice3_admissible : ∀ n ∈ slice3, rowAdmissible n := by
  intro n h
  simp only [slice3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound4761 (by decide)
  · exact rowAdmissible_of_cost chiefBound4784 (by decide)
  · exact rowAdmissible_of_cost chiefBound4800 (by decide)
  · exact rowAdmissible_of_cost chiefBound4802 (by decide)
  · exact rowAdmissible_of_cost chiefBound4805 (by decide)
  · exact rowAdmissible_of_cost chiefBound4830 (by decide)
  · exact rowAdmissible_of_cost chiefBound4840 (by decide)
  · exact rowAdmissible_of_cost chiefBound4851 (by decide)
  · exact rowAdmissible_of_cost chiefBound4860 (by decide)
  · exact rowAdmissible_of_cost chiefBound4896 (by decide)
  · exact rowAdmissible_of_cost chiefBound4900 (by decide)
  · exact rowAdmissible_of_cost chiefBound4913 (by decide)
  · exact rowAdmissible_of_cost chiefBound4914 (by decide)
  · exact rowAdmissible_of_cost chiefBound4928 (by decide)
  · exact rowAdmissible_of_cost chiefBound4950 (by decide)
  · exact rowAdmissible_of_cost chiefBound4960 (by decide)

private def slice4 : List ℕ := [4968, 5000, 5040, 5041, 5043, 5046, 5054, 5070, 5075, 5082, 5096, 5103, 5104, 5112, 5120, 5145]

private theorem slice4_admissible : ∀ n ∈ slice4, rowAdmissible n := by
  intro n h
  simp only [slice4, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound4968 (by decide)
  · exact rowAdmissible_of_cost chiefBound5000 (by decide)
  · exact rowAdmissible_of_cost chiefBound5040 (by decide)
  · exact rowAdmissible_of_cost chiefBound5041 (by decide)
  · exact rowAdmissible_of_cost chiefBound5043 (by decide)
  · exact rowAdmissible_of_cost chiefBound5046 (by decide)
  · exact rowAdmissible_of_cost chiefBound5054 (by decide)
  · exact rowAdmissible_of_cost chiefBound5070 (by decide)
  · exact rowAdmissible_of_cost chiefBound5075 (by decide)
  · exact rowAdmissible_of_cost chiefBound5082 (by decide)
  · exact rowAdmissible_of_cost chiefBound5096 (by decide)
  · exact rowAdmissible_of_cost chiefBound5103 (by decide)
  · exact rowAdmissible_of_cost chiefBound5104 (by decide)
  · exact rowAdmissible_of_cost chiefBound5112 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound5145 (by decide)

private def slice5 : List ℕ := [5148, 5166, 5184, 5200, 5202, 5220, 5236, 5250, 5265, 5280, 5290, 5292, 5313, 5320, 5324, 5329]

private theorem slice5_admissible : ∀ n ∈ slice5, rowAdmissible n := by
  intro n h
  simp only [slice5, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound5148 (by decide)
  · exact rowAdmissible_of_cost chiefBound5166 (by decide)
  · exact rowAdmissible_of_cost chiefBound5184 (by decide)
  · exact rowAdmissible_of_cost chiefBound5200 (by decide)
  · exact rowAdmissible_of_cost chiefBound5202 (by decide)
  · exact rowAdmissible_of_cost chiefBound5220 (by decide)
  · exact rowAdmissible_of_cost chiefBound5236 (by decide)
  · exact rowAdmissible_of_cost chiefBound5250 (by decide)
  · exact rowAdmissible_of_cost chiefBound5265 (by decide)
  · exact rowAdmissible_of_cost chiefBound5280 (by decide)
  · exact rowAdmissible_of_cost chiefBound5290 (by decide)
  · exact rowAdmissible_of_cost chiefBound5292 (by decide)
  · exact rowAdmissible_of_cost chiefBound5313 (by decide)
  · exact rowAdmissible_of_cost chiefBound5320 (by decide)
  · exact rowAdmissible_of_cost chiefBound5324 (by decide)
  · exact rowAdmissible_of_cost chiefBound5329 (by decide)

private def slice6 : List ℕ := [5346, 5355, 5376, 5400, 5408, 5415, 5445, 5460, 5472, 5476, 5488, 5500, 5508, 5520, 5544, 5547]

private theorem slice6_admissible : ∀ n ∈ slice6, rowAdmissible n := by
  intro n h
  simp only [slice6, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound5346 (by decide)
  · exact rowAdmissible_of_cost chiefBound5355 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound5400 (by decide)
  · exact rowAdmissible_of_cost chiefBound5408 (by decide)
  · exact rowAdmissible_of_cost chiefBound5415 (by decide)
  · exact rowAdmissible_of_cost chiefBound5445 (by decide)
  · exact rowAdmissible_of_cost chiefBound5460 (by decide)
  · exact rowAdmissible_of_cost chiefBound5472 (by decide)
  · exact rowAdmissible_of_cost chiefBound5476 (by decide)
  · exact rowAdmissible_of_cost chiefBound5488 (by decide)
  · exact rowAdmissible_of_cost chiefBound5500 (by decide)
  · exact rowAdmissible_of_cost chiefBound5508 (by decide)
  · exact rowAdmissible_of_cost chiefBound5520 (by decide)
  · exact rowAdmissible_of_cost chiefBound5544 (by decide)
  · exact rowAdmissible_of_cost chiefBound5547 (by decide)

private def slice7 : List ℕ := [5550, 5577, 5590, 5600, 5616, 5618, 5625, 5632, 5670, 5676, 5700, 5724, 5760, 5766, 5776, 5780]

private theorem slice7_admissible : ∀ n ∈ slice7, rowAdmissible n := by
  intro n h
  simp only [slice7, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound5550 (by decide)
  · exact rowAdmissible_of_cost chiefBound5577 (by decide)
  · exact rowAdmissible_of_cost chiefBound5590 (by decide)
  · exact rowAdmissible_of_cost chiefBound5600 (by decide)
  · exact rowAdmissible_of_cost chiefBound5616 (by decide)
  · exact rowAdmissible_of_cost chiefBound5618 (by decide)
  · exact rowAdmissible_of_cost chiefBound5625 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound5670 (by decide)
  · exact rowAdmissible_of_cost chiefBound5676 (by decide)
  · exact rowAdmissible_of_cost chiefBound5700 (by decide)
  · exact rowAdmissible_of_cost chiefBound5724 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound5766 (by decide)
  · exact rowAdmissible_of_cost chiefBound5776 (by decide)
  · exact rowAdmissible_of_cost chiefBound5780 (by decide)

private def slice8 : List ℕ := [5808, 5814, 5819, 5824, 5832, 5852, 5880, 5887, 5915, 5928, 5929, 5940, 5950, 5952, 6000, 6006]

private theorem slice8_admissible : ∀ n ∈ slice8, rowAdmissible n := by
  intro n h
  simp only [slice8, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound5808 (by decide)
  · exact rowAdmissible_of_cost chiefBound5814 (by decide)
  · exact rowAdmissible_of_cost chiefBound5819 (by decide)
  · exact rowAdmissible_of_cost chiefBound5824 (by decide)
  · exact rowAdmissible_of_cost chiefBound5832 (by decide)
  · exact rowAdmissible_of_cost chiefBound5852 (by decide)
  · exact rowAdmissible_of_cost chiefBound5880 (by decide)
  · exact rowAdmissible_of_cost chiefBound5887 (by decide)
  · exact rowAdmissible_of_cost chiefBound5915 (by decide)
  · exact rowAdmissible_of_cost chiefBound5928 (by decide)
  · exact rowAdmissible_of_cost chiefBound5929 (by decide)
  · exact rowAdmissible_of_cost chiefBound5940 (by decide)
  · exact rowAdmissible_of_cost chiefBound5950 (by decide)
  · exact rowAdmissible_of_cost chiefBound5952 (by decide)
  · exact rowAdmissible_of_cost chiefBound6000 (by decide)
  · exact rowAdmissible_of_cost chiefBound6006 (by decide)

private def slice9 : List ℕ := [6048, 6050, 6072, 6075, 6080, 6084, 6090, 6120, 6125, 6144, 6156, 6160, 6174, 6188, 6240, 6241]

private theorem slice9_admissible : ∀ n ∈ slice9, rowAdmissible n := by
  intro n h
  simp only [slice9, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound6048 (by decide)
  · exact rowAdmissible_of_cost chiefBound6050 (by decide)
  · exact rowAdmissible_of_cost chiefBound6072 (by decide)
  · exact rowAdmissible_of_cost chiefBound6075 (by decide)
  · exact rowAdmissible_of_cost chiefBound6080 (by decide)
  · exact rowAdmissible_of_cost chiefBound6084 (by decide)
  · exact rowAdmissible_of_cost chiefBound6090 (by decide)
  · exact rowAdmissible_of_cost chiefBound6120 (by decide)
  · exact rowAdmissible_of_cost chiefBound6125 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound6156 (by decide)
  · exact rowAdmissible_of_cost chiefBound6160 (by decide)
  · exact rowAdmissible_of_cost chiefBound6174 (by decide)
  · exact rowAdmissible_of_cost chiefBound6188 (by decide)
  · exact rowAdmissible_of_cost chiefBound6240 (by decide)
  · exact rowAdmissible_of_cost chiefBound6241 (by decide)

private def slice10 : List ℕ := [6250, 6272, 6300, 6318, 6320, 6336, 6348, 6358, 6370, 6375, 6400, 6426, 6435, 6440, 6468, 6480]

private theorem slice10_admissible : ∀ n ∈ slice10, rowAdmissible n := by
  intro n h
  simp only [slice10, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound6250 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound6300 (by decide)
  · exact rowAdmissible_of_cost chiefBound6318 (by decide)
  · exact rowAdmissible_of_cost chiefBound6320 (by decide)
  · exact rowAdmissible_of_cost chiefBound6336 (by decide)
  · exact rowAdmissible_of_cost chiefBound6348 (by decide)
  · exact rowAdmissible_of_cost chiefBound6358 (by decide)
  · exact rowAdmissible_of_cost chiefBound6370 (by decide)
  · exact rowAdmissible_of_cost chiefBound6375 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound6426 (by decide)
  · exact rowAdmissible_of_cost chiefBound6435 (by decide)
  · exact rowAdmissible_of_cost chiefBound6440 (by decide)
  · exact rowAdmissible_of_cost chiefBound6468 (by decide)
  · exact rowAdmissible_of_cost chiefBound6480 (by decide)

private def slice11 : List ℕ := [6498, 6517, 6534, 6545, 6552, 6561, 6591, 6600, 6615, 6624, 6627, 6655, 6656, 6664, 6669, 6720]

private theorem slice11_admissible : ∀ n ∈ slice11, rowAdmissible n := by
  intro n h
  simp only [slice11, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound6498 (by decide)
  · exact rowAdmissible_of_cost chiefBound6517 (by decide)
  · exact rowAdmissible_of_cost chiefBound6534 (by decide)
  · exact rowAdmissible_of_cost chiefBound6545 (by decide)
  · exact rowAdmissible_of_cost chiefBound6552 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound6591 (by decide)
  · exact rowAdmissible_of_cost chiefBound6600 (by decide)
  · exact rowAdmissible_of_cost chiefBound6615 (by decide)
  · exact rowAdmissible_of_cost chiefBound6624 (by decide)
  · exact rowAdmissible_of_cost chiefBound6627 (by decide)
  · exact rowAdmissible_of_cost chiefBound6655 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound6664 (by decide)
  · exact rowAdmissible_of_cost chiefBound6669 (by decide)
  · exact rowAdmissible_of_cost chiefBound6720 (by decide)

private def slice12 : List ℕ := [6724, 6728, 6732, 6750, 6760, 6768, 6776, 6786, 6804, 6825, 6840, 6845, 6859, 6860, 6864, 6888]

private theorem slice12_admissible : ∀ n ∈ slice12, rowAdmissible n := by
  intro n h
  simp only [slice12, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound6724 (by decide)
  · exact rowAdmissible_of_cost chiefBound6728 (by decide)
  · exact rowAdmissible_of_cost chiefBound6732 (by decide)
  · exact rowAdmissible_of_cost chiefBound6750 (by decide)
  · exact rowAdmissible_of_cost chiefBound6760 (by decide)
  · exact rowAdmissible_of_cost chiefBound6768 (by decide)
  · exact rowAdmissible_of_cost chiefBound6776 (by decide)
  · exact rowAdmissible_of_cost chiefBound6786 (by decide)
  · exact rowAdmissible_of_cost chiefBound6804 (by decide)
  · exact rowAdmissible_of_cost chiefBound6825 (by decide)
  · exact rowAdmissible_of_cost chiefBound6840 (by decide)
  · exact rowAdmissible_of_cost chiefBound6845 (by decide)
  · exact rowAdmissible_of_cost chiefBound6859 (by decide)
  · exact rowAdmissible_of_cost chiefBound6860 (by decide)
  · exact rowAdmissible_of_cost chiefBound6864 (by decide)
  · exact rowAdmissible_of_cost chiefBound6888 (by decide)

private def slice13 : List ℕ := [6889, 6900, 6912, 6930, 6936, 6944, 6960, 6962, 6972, 7000, 7020, 7040, 7056, 7080, 7098, 7128]

private theorem slice13_admissible : ∀ n ∈ slice13, rowAdmissible n := by
  intro n h
  simp only [slice13, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound6889 (by decide)
  · exact rowAdmissible_of_cost chiefBound6900 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound6930 (by decide)
  · exact rowAdmissible_of_cost chiefBound6936 (by decide)
  · exact rowAdmissible_of_cost chiefBound6944 (by decide)
  · exact rowAdmissible_of_cost chiefBound6960 (by decide)
  · exact rowAdmissible_of_cost chiefBound6962 (by decide)
  · exact rowAdmissible_of_cost chiefBound6972 (by decide)
  · exact rowAdmissible_of_cost chiefBound7000 (by decide)
  · exact rowAdmissible_of_cost chiefBound7020 (by decide)
  · exact rowAdmissible_of_cost chiefBound7040 (by decide)
  · exact rowAdmissible_of_cost chiefBound7056 (by decide)
  · exact rowAdmissible_of_cost chiefBound7080 (by decide)
  · exact rowAdmissible_of_cost chiefBound7098 (by decide)
  · exact rowAdmissible_of_cost chiefBound7128 (by decide)

private def slice14 : List ℕ := [7140, 7168, 7176, 7200, 7203, 7220, 7225, 7260, 7280, 7290, 7296, 7315, 7344, 7350, 7371, 7392]

private theorem slice14_admissible : ∀ n ∈ slice14, rowAdmissible n := by
  intro n h
  simp only [slice14, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound7140 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound7176 (by decide)
  · exact rowAdmissible_of_cost chiefBound7200 (by decide)
  · exact rowAdmissible_of_cost chiefBound7203 (by decide)
  · exact rowAdmissible_of_cost chiefBound7220 (by decide)
  · exact rowAdmissible_of_cost chiefBound7225 (by decide)
  · exact rowAdmissible_of_cost chiefBound7260 (by decide)
  · exact rowAdmissible_of_cost chiefBound7280 (by decide)
  · exact rowAdmissible_of_cost chiefBound7290 (by decide)
  · exact rowAdmissible_of_cost chiefBound7296 (by decide)
  · exact rowAdmissible_of_cost chiefBound7315 (by decide)
  · exact rowAdmissible_of_cost chiefBound7344 (by decide)
  · exact rowAdmissible_of_cost chiefBound7350 (by decide)
  · exact rowAdmissible_of_cost chiefBound7371 (by decide)
  · exact rowAdmissible_of_cost chiefBound7392 (by decide)

private def slice15 : List ℕ := [7396, 7406, 7425, 7442, 7452, 7488, 7500, 7560, 7569, 7581, 7600, 7605, 7623, 7644, 7650, 7656]

private theorem slice15_admissible : ∀ n ∈ slice15, rowAdmissible n := by
  intro n h
  simp only [slice15, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound7396 (by decide)
  · exact rowAdmissible_of_cost chiefBound7406 (by decide)
  · exact rowAdmissible_of_cost chiefBound7425 (by decide)
  · exact rowAdmissible_of_cost chiefBound7442 (by decide)
  · exact rowAdmissible_of_cost chiefBound7452 (by decide)
  · exact rowAdmissible_of_cost chiefBound7488 (by decide)
  · exact rowAdmissible_of_cost chiefBound7500 (by decide)
  · exact rowAdmissible_of_cost chiefBound7560 (by decide)
  · exact rowAdmissible_of_cost chiefBound7569 (by decide)
  · exact rowAdmissible_of_cost chiefBound7581 (by decide)
  · exact rowAdmissible_of_cost chiefBound7600 (by decide)
  · exact rowAdmissible_of_cost chiefBound7605 (by decide)
  · exact rowAdmissible_of_cost chiefBound7623 (by decide)
  · exact rowAdmissible_of_cost chiefBound7644 (by decide)
  · exact rowAdmissible_of_cost chiefBound7650 (by decide)
  · exact rowAdmissible_of_cost chiefBound7656 (by decide)

private def slice16 : List ℕ := [7680, 7688, 7700, 7722, 7728, 7744, 7750, 7776, 7800, 7803, 7812, 7830, 7840, 7854, 7875, 7920]

private theorem slice16_admissible : ∀ n ∈ slice16, rowAdmissible n := by
  intro n h
  simp only [slice16, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound7688 (by decide)
  · exact rowAdmissible_of_cost chiefBound7700 (by decide)
  · exact rowAdmissible_of_cost chiefBound7722 (by decide)
  · exact rowAdmissible_of_cost chiefBound7728 (by decide)
  · exact rowAdmissible_of_cost chiefBound7744 (by decide)
  · exact rowAdmissible_of_cost chiefBound7750 (by decide)
  · exact rowAdmissible_of_cost chiefBound7776 (by decide)
  · exact rowAdmissible_of_cost chiefBound7800 (by decide)
  · exact rowAdmissible_of_cost chiefBound7803 (by decide)
  · exact rowAdmissible_of_cost chiefBound7812 (by decide)
  · exact rowAdmissible_of_cost chiefBound7830 (by decide)
  · exact rowAdmissible_of_cost chiefBound7840 (by decide)
  · exact rowAdmissible_of_cost chiefBound7854 (by decide)
  · exact rowAdmissible_of_cost chiefBound7875 (by decide)
  · exact rowAdmissible_of_cost chiefBound7920 (by decide)

private def slice17 : List ℕ := [7921, 7935, 7936, 7938, 7956, 7980, 7986, 8000, 8008, 8010, 8019, 8050, 8064, 8092, 8100, 8112]

private theorem slice17_admissible : ∀ n ∈ slice17, rowAdmissible n := by
  intro n h
  simp only [slice17, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound7921 (by decide)
  · exact rowAdmissible_of_cost chiefBound7935 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound7938 (by decide)
  · exact rowAdmissible_of_cost chiefBound7956 (by decide)
  · exact rowAdmissible_of_cost chiefBound7980 (by decide)
  · exact rowAdmissible_of_cost chiefBound7986 (by decide)
  · exact rowAdmissible_of_cost chiefBound8000 (by decide)
  · exact rowAdmissible_of_cost chiefBound8008 (by decide)
  · exact rowAdmissible_of_cost chiefBound8010 (by decide)
  · exact rowAdmissible_of_cost chiefBound8019 (by decide)
  · exact rowAdmissible_of_cost chiefBound8050 (by decide)
  · exact Or.inl (by decide)
  · exact rowAdmissible_of_cost chiefBound8092 (by decide)
  · exact rowAdmissible_of_cost chiefBound8100 (by decide)
  · exact rowAdmissible_of_cost chiefBound8112 (by decide)

private def slice18 : List ℕ := [8125, 8160, 8190]

private theorem slice18_admissible : ∀ n ∈ slice18, rowAdmissible n := by
  intro n h
  simp only [slice18, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact rowAdmissible_of_cost chiefBound8125 (by decide)
  · exact rowAdmissible_of_cost chiefBound8160 (by decide)
  · exact rowAdmissible_of_cost chiefBound8190 (by decide)

private def slices : List (List ℕ) := [slice0, slice1, slice2, slice3, slice4, slice5, slice6, slice7, slice8, slice9, slice10, slice11, slice12, slice13, slice14, slice15, slice16, slice17, slice18]

theorem solvableResidual_subset_orders : solvableResidual ⊆ solvableResidualOrders := by
  intro n hn
  obtain ⟨hr, hexp⟩ := mem_filter.mp hn
  have hp := residual_subset_primeResidualOrders hr
  have hl : n ∈ primeResidualList := hp
  have he : primeResidualList = slices.flatten := by rfl
  obtain ⟨t, ht, hnt⟩ := List.mem_flatten.mp (he ▸ hl)
  have h : rowAdmissible n := by
    simp only [slices, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact h.resolve_right (Nat.not_le_of_lt hexp)

end Erdos1160.SeedThirteen
