module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order13572Involutions
import all Erdos1160.SeedFourteenCentralizingFixedRows
import all Erdos1160.SeedFourteenOrder14000
import all Erdos1160.SeedFourteenPrimeSquareLocalRows
import all Erdos1160.SeedFourteenPrimeSuccessorExclusions
import all Erdos1160.SeedFourteenScreenedSharedActions

/-! # Simple factor exclusions at orders 13520 to 14080 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_13520 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 13520) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_13520.le H he _hns

private theorem excluded_13552 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 13552) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_13552.le H he _hns

private theorem excluded_13572 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 13572) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_13572.le H he _hns

private theorem excluded_13728 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 13728) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order13728_simple_eq_zero.le H he inferInstance

private theorem excluded_13776 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 13776) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order13776_simple_eq_zero.le H he inferInstance

private theorem excluded_13944 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 13944) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order13944_simple_eq_zero.le H he inferInstance

private theorem excluded_14000 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 14000) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_14000.le H he _hns

private theorem excluded_14080 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 14080) : False := by
  exact false_of_empty_count _ SeedFourteen.gWith_order14080_simple_eq_zero.le H he inferInstance

theorem zeroFactorBlock8_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([13520, 13552, 13572, 13728, 13776, 13944, 14000, 14080].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact excluded_13520 H hns h
  · exact excluded_13552 H hns h
  · exact excluded_13572 H hns h
  · exact excluded_13728 H hns h
  · exact excluded_13776 H hns h
  · exact excluded_13944 H hns h
  · exact excluded_14000 H hns h
  · exact excluded_14080 H hns h

end Erdos1160.SeedFifteen
