module

public import Erdos1160.SeedThirteenEvenNonsolvableBlock
public import Erdos1160.SeedThirteenAfterNormalizerIncidence
public import Erdos1160.CumulativeThirteenAfterTransfer
public import Erdos1160.PrimeResidualCoverageCompact
import all Erdos1160.SeedThirteenInverseFusionRows

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def openEvenNonsolvableOrders : Finset ℕ := [4200, 4212, 4320, 4400, 4500, 4536, 4620, 4680, 4800, 4896, 4928, 4960, 5040, 5148, 5292, 5376, 5400, 5460, 5472, 5600, 5616, 5760, 5880, 5940, 5952, 6000, 6048, 6072, 6240, 6300, 6336, 6480, 6600, 6720, 6804, 6840, 6864, 6888, 7000, 7056, 7200, 7296, 7488, 7560, 7644, 7680, 7800, 7920, 8064, 8100, 8160].toFinset

def excludedEvenOrders0 : Finset ℕ := [4116, 4144, 4224, 4232, 4290, 4312, 4332, 4350, 4352, 4356, 4374, 4394, 4410, 4416, 4418, 4420].toFinset

def excludedEvenOrders1 : Finset ℕ := [4550, 4590, 4608, 4624, 4732, 4752, 4784, 4802, 4830, 4840, 4914, 4968, 5000, 5046, 5054, 5070].toFinset

def excludedEvenOrders2 : Finset ℕ := [5082, 5096, 5112, 5120, 5166, 5184, 5202, 5250, 5290, 5324, 5346, 5408, 5476, 5488, 5500, 5550].toFinset

def excludedEvenOrders3 : Finset ℕ := [5590, 5618, 5632, 5670, 5676, 5766, 5776, 5780, 5808, 5814, 5824, 5832, 5928, 5950, 6006, 6050].toFinset

def excludedEvenOrders4 : Finset ℕ := [6084, 6090, 6144, 6156, 6174, 6188, 6250, 6272, 6318, 6320, 6348, 6358, 6370, 6400, 6426, 6468].toFinset

def excludedEvenOrders5 : Finset ℕ := [6498, 6534, 6624, 6656, 6664, 6724, 6728, 6750, 6768, 6786, 6860, 6912, 6930, 6936, 6944, 6962].toFinset

def excludedEvenOrders6 : Finset ℕ := [6972, 7098, 7128, 7168, 7176, 7220, 7290, 7350, 7396, 7406, 7442, 7650, 7656, 7688, 7700, 7722].toFinset

def excludedEvenOrders7 : Finset ℕ := [7744, 7750, 7776, 7830, 7840, 7854, 7936, 7938, 7986, 8000, 8008, 8010, 8050, 8092, 8112, 8190].toFinset

def excludedEvenOrders : Finset ℕ := excludedEvenOrders0 ∪ excludedEvenOrders1 ∪ excludedEvenOrders2 ∪ excludedEvenOrders3 ∪ excludedEvenOrders4 ∪ excludedEvenOrders5 ∪ excludedEvenOrders6 ∪ excludedEvenOrders7

abbrev excludedDivisorsCertificate (n : ℕ) :=
  ∀ m ∈ socleFactoredDivisors n, m.primeFactors.card ≤ 2 ∨
    (∃ a ∈ cumulativeTwelveSimpleDivisorOrders, m ∣ a) ∨
    ∃ p ∈ m.primeFactors, failedSylowTest m p (m.primeFactorsList.count p)

theorem not_mem_nonsolvableResidual_of_excludedDivisorsCertificate {n : ℕ}
    (hc : excludedDivisorsCertificate n) : n ∉ nonsolvableResidual := by
  intro hm
  obtain ⟨_, m, hd, h⟩ := mem_filter.mp hm
  exact impossibleProper_sound (hc m (socleFactoredDivisors_eq n ▸ hd)) h

end Erdos1160.SeedThirteen
