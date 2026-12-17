module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order8580Simple
import all Erdos1160.SeedFourteenAdditionalIncidenceRows
import all Erdos1160.SeedFourteenCentralizingFixedRows
import all Erdos1160.SeedFourteenExcludedSylowRows
import all Erdos1160.SeedFourteenSharedSylowActions
import all Erdos1160.SeedFourteenThirteenCycleRows

/-! # Simple factor exclusions at orders 8320 to 9000 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_8320 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 8320) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.repeated_zero_8320.le H he _hns

private theorem excluded_8424 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 8424) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order8424_simple_eq_zero.le H he inferInstance

private theorem excluded_8580 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 8580) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order8580_simple_eq_zero.le H he inferInstance

private theorem excluded_8624 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 8624) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.repeated_zero_8624.le H he _hns

private theorem excluded_8800 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 8800) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order8800_simple_eq_zero.le H he inferInstance

private theorem excluded_8840 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 8840) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.repeated_zero_8840.le H he _hns

private theorem excluded_8960 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 8960) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_8960.le H he _hns

private theorem excluded_9000 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 9000) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order9000_simple_eq_zero.le H he inferInstance

theorem zeroFactorBlock2_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([8320, 8424, 8580, 8624, 8800, 8840, 8960, 9000].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact excluded_8320 H hns h
  · exact excluded_8424 H hns h
  · exact excluded_8580 H hns h
  · exact excluded_8624 H hns h
  · exact excluded_8800 H hns h
  · exact excluded_8840 H hns h
  · exact excluded_8960 H hns h
  · exact excluded_9000 H hns h

end Erdos1160.SeedFifteen
