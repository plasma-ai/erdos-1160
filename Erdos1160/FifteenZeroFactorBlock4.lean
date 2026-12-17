module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order10080Simple
import all Erdos1160.Order9900Simple
import all Erdos1160.SeedFourteenAdditionalIncidenceRows
import all Erdos1160.SeedFourteenCentralizingFixedRows
import all Erdos1160.SeedFourteenExcludedSylowRows
import all Erdos1160.SeedFourteenInverseFusionRows
import all Erdos1160.SeedFourteenPrimeSuccessorExclusions
import all Erdos1160.SeedFourteenScreenedSharedActions

/-! # Simple factor exclusions at orders 9856 to 10400 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_9856 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9856) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_9856.le H he _hns

private theorem excluded_9900 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9900) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order9900_simple_eq_zero.le H he inferInstance

private theorem excluded_9920 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9920) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order9920_simple_eq_zero.le H he inferInstance

private theorem excluded_10080 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 10080) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order10080_simple_eq_zero.le H he inferInstance

private theorem excluded_10208 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 10208) : False := by
  exact false_of_empty_count _ SeedFourteen.gWith_order10208_simple_eq_zero.le H he inferInstance

private theorem excluded_10224 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 10224) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.inverseFusion_zero_10224.le H he _hns

private theorem excluded_10296 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 10296) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order10296_simple_eq_zero.le H he inferInstance

private theorem excluded_10400 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 10400) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.repeated_zero_10400.le H he _hns

theorem zeroFactorBlock4_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([9856, 9900, 9920, 10080, 10208, 10224, 10296, 10400].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact excluded_9856 H hns h
  · exact excluded_9900 H hns h
  · exact excluded_9920 H hns h
  · exact excluded_10080 H hns h
  · exact excluded_10208 H hns h
  · exact excluded_10224 H hns h
  · exact excluded_10296 H hns h
  · exact excluded_10400 H hns h

end Erdos1160.SeedFifteen
