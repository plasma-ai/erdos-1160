module

public import Erdos1160.ComplementExclusions
public import Erdos1160.FifteenCharacterChecks
public import Erdos1160.FifteenInvolutionChecks
public import Erdos1160.KleinExclusions
public import Erdos1160.MultipleExclusions
public import Erdos1160.Order16800Characters
public import Erdos1160.Order18144Characters
public import Erdos1160.Order22464Characters
public import Erdos1160.Order23100Characters
public import Erdos1160.Order23520Characters
public import Erdos1160.Order25200Characters
public import Erdos1160.Order26880Characters
public import Erdos1160.Order27216Characters
public import Erdos1160.Order29400Characters
public import Erdos1160.Order29484Characters
public import Erdos1160.Order29700Characters
public import Erdos1160.Order30240Characters

/-! # Character degree exclusions at exponent fifteen -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

/-- Orders excluded by the character equations. -/
def characterExclusions : Finset ℕ := [
  16416, 16800, 16848, 17160, 17280, 17600, 17640, 17952, 18144, 18240, 18480, 18900, 19008,
  19200, 19344, 19404, 19656, 19800, 20592, 21420, 21840, 21924, 22000, 22032, 22464, 22680,
  22800, 23040, 23100, 23256, 23400, 23520, 23760, 23940, 24024, 24192, 24300, 24480, 24624,
  25200, 25480, 25740, 26040, 26400, 26880, 27144, 27216, 27300, 27600, 27720, 27864, 28080,
  28512, 28560, 28704, 29016, 29400, 29484, 29568, 29700, 29808, 29952, 30240, 30400, 30800,
  30888, 31200, 31500, 31680, 31920, 32640, 32760].toFinset

theorem simple_zero_of_character_exclusion {n : ℕ} (hn : n ∈ characterExclusions) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  simp only [characterExclusions, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false] at hn
  rcases hn with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl
  · exact simple_16416_eq_zero
  · exact simple_16800_eq_zero
  · exact simple_16848_eq_zero
  · exact simple_17160_eq_zero
  · exact simple_17280_eq_zero
  · exact simple_17600_eq_zero
  · exact simple_17640_eq_zero
  · exact simple_17952_eq_zero
  · exact simple_18144_eq_zero
  · exact simple_18240_eq_zero
  · exact simple_18480_eq_zero
  · exact simple_18900_eq_zero
  · exact simple_19008_eq_zero
  · exact simple_19200_eq_zero
  · exact simple_19344_eq_zero
  · exact simple_19404_eq_zero
  · exact simple_19656_eq_zero
  · exact simple_19800_eq_zero
  · exact simple_20592_eq_zero
  · exact simple_21420_eq_zero
  · exact simple_21840_eq_zero
  · exact simple_21924_eq_zero
  · exact simple_22000_eq_zero
  · exact simple_22032_eq_zero
  · exact simple_22464_eq_zero
  · exact simple_22680_eq_zero
  · exact simple_22800_eq_zero
  · exact simple_23040_eq_zero
  · exact simple_23100_eq_zero
  · exact simple_23256_eq_zero
  · exact simple_23400_eq_zero
  · exact simple_23520_eq_zero
  · exact simple_23760_eq_zero
  · exact simple_23940_eq_zero
  · exact simple_24024_eq_zero
  · exact simple_24192_eq_zero
  · exact simple_24300_eq_zero
  · exact simple_24480_eq_zero
  · exact simple_24624_eq_zero
  · exact simple_25200_eq_zero
  · exact simple_25480_eq_zero
  · exact simple_25740_eq_zero
  · exact simple_26040_eq_zero
  · exact simple_26400_eq_zero
  · exact simple_26880_eq_zero
  · exact simple_27144_eq_zero
  · exact simple_27216_eq_zero
  · exact simple_27300_eq_zero
  · exact simple_27600_eq_zero
  · exact simple_27720_eq_zero
  · exact simple_27864_eq_zero
  · exact simple_28080_eq_zero
  · exact simple_28512_eq_zero
  · exact simple_28560_eq_zero
  · exact simple_28704_eq_zero
  · exact simple_29016_eq_zero
  · exact Order29400.simple_29400_eq_zero
  · exact simple_29484_eq_zero
  · exact simple_29568_eq_zero
  · exact simple_29700_eq_zero
  · exact simple_29808_eq_zero
  · exact simple_29952_eq_zero
  · exact simple_30240_eq_zero
  · exact simple_30400_eq_zero
  · exact simple_30800_eq_zero
  · exact simple_30888_eq_zero
  · exact simple_31200_eq_zero
  · exact simple_31500_eq_zero
  · exact simple_31680_eq_zero
  · exact simple_31920_eq_zero
  · exact simple_32640_eq_zero
  · exact simple_32760_eq_zero

end Erdos1160.SeedFifteen
