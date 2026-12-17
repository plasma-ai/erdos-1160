module

public import Erdos1160.CumulativeThirteenStructuralResidual
public import Erdos1160.SeedThirteenSolvableBinaryRows
public import Erdos1160.SeedThirteenSolvablePrimeRows
public import Erdos1160.SeedThirteenSolvableLargeCofactorRows

public section

open Finset

namespace Erdos1160.SeedThirteen

@[expose] def coveredSolvableOrders : Finset ℕ :=
  [4352, 4374, 5632, 5760, 6272, 6656, 7936, 8064].toFinset

@[expose] def coveredSolvableCap : ℕ → ℕ
  | 4352 => 536800226781
  | 4374 => 805693732956229019850793
  | 5632 => 144115188075855872
  | 5760 => 200568238639883612974029137
  | 6272 => 5075970430004322927088274
  | 6656 => 144115188075855872
  | 7936 => 65056848189560361781721612
  | 8064 => 235470292758703813726112137
  | _ => 0

theorem solvable_le_of_mem_coveredSolvableOrders {n : ℕ} (hn : n ∈ coveredSolvableOrders) :
    gWith (fun G => Group.IsSolvable G) n ≤ coveredSolvableCap n := by
  simp only [coveredSolvableOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact solvable_4352
  · exact solvable_4374
  · exact solvable_5632
  · exact solvable_5760
  · exact solvable_6272
  · exact solvable_6656
  · exact solvable_7936
  · exact solvable_8064

end Erdos1160.SeedThirteen
