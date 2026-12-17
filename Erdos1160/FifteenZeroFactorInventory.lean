module

public import Erdos1160.FifteenProperFactorInventory
public import Erdos1160.FifteenZeroFactorBlock0
public import Erdos1160.FifteenZeroFactorBlock1
public import Erdos1160.FifteenZeroFactorBlock10
public import Erdos1160.FifteenZeroFactorBlock11
public import Erdos1160.FifteenZeroFactorBlock2
public import Erdos1160.FifteenZeroFactorBlock3
public import Erdos1160.FifteenZeroFactorBlock4
public import Erdos1160.FifteenZeroFactorBlock5
public import Erdos1160.FifteenZeroFactorBlock6
public import Erdos1160.FifteenZeroFactorBlock7
public import Erdos1160.FifteenZeroFactorBlock8
public import Erdos1160.FifteenZeroFactorBlock9

/-! # Proper divisors excluded by individual group counts -/

@[expose] public section

open Finset Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private def zeroBlocks : List (Finset ℕ) := [
  [2808, 3168, 3648, 3744, 4320, 4928, 5148, 5460].toFinset,
  [5472, 6336, 6600, 6864, 7296, 7488, 8160, 8288].toFinset,
  [8320, 8424, 8580, 8624, 8800, 8840, 8960, 9000].toFinset,
  [9408, 9504, 9520, 9568, 9600, 9672, 9720, 9800].toFinset,
  [9856, 9900, 9920, 10080, 10208, 10224, 10296, 10400].toFinset,
  [10472, 10500, 10584, 10692, 10800, 11016, 11088, 11100].toFinset,
  [11232, 11448, 11628, 11700, 11704, 11856, 12144, 12240].toFinset,
  [12312, 12320, 12348, 12432, 12636, 12640, 12672, 12880].toFinset,
  [13520, 13552, 13572, 13728, 13776, 13944, 14000, 14080].toFinset,
  [14400, 14560, 14592, 14700, 14904, 14976, 15200, 15288].toFinset,
  [15312, 15444, 15680, 15708, 15876, 15960, 16020, 16200].toFinset,
  [16320].toFinset]

theorem zeroFactorInventory_false (G : FiniteGrp.{0}) [IsSimpleGroup G] (hns : ¬ Group.IsSolvable G)
    (hm : Nat.card G ∈ zeroFactorInventory) : False := by
  have hc : ∀ m ∈ zeroFactorInventory, ∃ B ∈ zeroBlocks, m ∈ B := by decide +kernel
  obtain ⟨B, hB, h⟩ := hc _ hm
  simp only [zeroBlocks, List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zeroFactorBlock0_false G hns h
  · exact zeroFactorBlock1_false G hns h
  · exact zeroFactorBlock2_false G hns h
  · exact zeroFactorBlock3_false G hns h
  · exact zeroFactorBlock4_false G hns h
  · exact zeroFactorBlock5_false G hns h
  · exact zeroFactorBlock6_false G hns h
  · exact zeroFactorBlock7_false G hns h
  · exact zeroFactorBlock8_false G hns h
  · exact zeroFactorBlock9_false G hns h
  · exact zeroFactorBlock10_false G hns h
  · exact zeroFactorBlock11_false G hns h

end Erdos1160.SeedFifteen
