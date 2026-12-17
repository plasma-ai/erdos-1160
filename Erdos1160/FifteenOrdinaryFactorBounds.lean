module

public import Erdos1160.FifteenOrdinaryFactorBounds0
public import Erdos1160.FifteenOrdinaryFactorBounds1
public import Erdos1160.FifteenOrdinaryFactorBounds10
public import Erdos1160.FifteenOrdinaryFactorBounds11
public import Erdos1160.FifteenOrdinaryFactorBounds12
public import Erdos1160.FifteenOrdinaryFactorBounds13
public import Erdos1160.FifteenOrdinaryFactorBounds14
public import Erdos1160.FifteenOrdinaryFactorBounds15
public import Erdos1160.FifteenOrdinaryFactorBounds2
public import Erdos1160.FifteenOrdinaryFactorBounds3
public import Erdos1160.FifteenOrdinaryFactorBounds4
public import Erdos1160.FifteenOrdinaryFactorBounds5
public import Erdos1160.FifteenOrdinaryFactorBounds6
public import Erdos1160.FifteenOrdinaryFactorBounds7
public import Erdos1160.FifteenOrdinaryFactorBounds8
public import Erdos1160.FifteenOrdinaryFactorBounds9
public import Erdos1160.FifteenOrdinaryFactorData

/-! # Combining the ordinary bounds for simple factors -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

private def factorBlocks : List (Finset ℕ) := [[60, 168, 336, 360, 504, 660, 720].toFinset,
  [1008, 1080, 1092, 1224, 1320, 1404, 1512].toFinset,
  [1560, 1620, 1680, 1716, 1920, 1980, 2016].toFinset,
  [2100, 2160, 2184, 2268, 2280, 2448, 2464].toFinset,
  [2520, 2800, 2976, 3024, 3120, 3240, 3360].toFinset,
  [3420, 3432, 3480, 3696, 3840, 3960, 4032].toFinset,
  [4080, 4200, 4536, 4620, 4680, 4800, 4896].toFinset,
  [4960, 5040, 5400, 5600, 5616, 5760, 5880].toFinset,
  [5940, 5952, 6048, 6072, 6240, 6300, 6480].toFinset,
  [6720, 6804, 6840, 6888, 7020, 7056, 7080].toFinset,
  [7200, 7392, 7560, 7800, 7920, 7980, 8064].toFinset,
  [8100, 8400, 8820, 9072, 9240, 9360, 9660].toFinset,
  [9828, 10920, 10944, 11200, 11340, 11760, 11880].toFinset,
  [12000, 12012, 12096, 12180, 12480, 12600, 13200].toFinset,
  [13440, 13500, 13608, 13800, 13860, 14040, 14784].toFinset,
  [14880, 15120, 15400, 15600, 15840, 16380].toFinset]

theorem ordinary_factor_bounds {s : ℕ} (hs : s ∈ ordinaryFactorOrders) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ ordinaryAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ ordinaryFactorCap s := by
  have hc : ∀ s ∈ ordinaryFactorOrders, ∃ B ∈ factorBlocks, s ∈ B := by decide +kernel
  obtain ⟨B, hB, hh⟩ := hc s hs
  simp only [factorBlocks, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
  · exact ordinary_factor_bounds_0 hh
  · exact ordinary_factor_bounds_1 hh
  · exact ordinary_factor_bounds_2 hh
  · exact ordinary_factor_bounds_3 hh
  · exact ordinary_factor_bounds_4 hh
  · exact ordinary_factor_bounds_5 hh
  · exact ordinary_factor_bounds_6 hh
  · exact ordinary_factor_bounds_7 hh
  · exact ordinary_factor_bounds_8 hh
  · exact ordinary_factor_bounds_9 hh
  · exact ordinary_factor_bounds_10 hh
  · exact ordinary_factor_bounds_11 hh
  · exact ordinary_factor_bounds_12 hh
  · exact ordinary_factor_bounds_13 hh
  · exact ordinary_factor_bounds_14 hh
  · exact ordinary_factor_bounds_15 hh

end Erdos1160.SeedFifteen
