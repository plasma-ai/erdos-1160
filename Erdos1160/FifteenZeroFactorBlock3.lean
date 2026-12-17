module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order9504Simple
import all Erdos1160.Order9600Simple
import all Erdos1160.SeedFourteenInverseFusionRows
import all Erdos1160.SeedFourteenPrimeSquareLocalRows
import all Erdos1160.SeedFourteenScreenedSharedActions
import all Erdos1160.SeedFourteenSharedLineRows
import all Erdos1160.SeedFourteenTwicePrimeSylowRows

/-! # Simple factor exclusions at orders 9408 to 9800 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_9408 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9408) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order9408_simple_eq_zero.le H he inferInstance

private theorem excluded_9504 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9504) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order9504_simple_eq_zero.le H he inferInstance

private theorem excluded_9520 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9520) : False := by
  exact false_of_empty_count _ SeedFourteen.gWith_order9520_simple_eq_zero.le H he inferInstance

private theorem excluded_9568 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9568) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.inverseFusion_zero_9568.le H he _hns

private theorem excluded_9600 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9600) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order9600_simple_eq_zero.le H he inferInstance

private theorem excluded_9672 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9672) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.inverseFusion_zero_9672.le H he _hns

private theorem excluded_9720 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9720) : False := by
  exact false_of_empty_count _ SeedFourteen.gWith_order9720_simple_eq_zero.le H he inferInstance

private theorem excluded_9800 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9800) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_9800.le H he _hns

theorem zeroFactorBlock3_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([9408, 9504, 9520, 9568, 9600, 9672, 9720, 9800].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact excluded_9408 H hns h
  · exact excluded_9504 H hns h
  · exact excluded_9520 H hns h
  · exact excluded_9568 H hns h
  · exact excluded_9600 H hns h
  · exact excluded_9672 H hns h
  · exact excluded_9720 H hns h
  · exact excluded_9800 H hns h

end Erdos1160.SeedFifteen
