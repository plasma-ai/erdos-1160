module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order14400Simple
import all Erdos1160.Order14560Simple
import all Erdos1160.Order14700Simple
import all Erdos1160.SeedFourteenCentralizingFixedRows
import all Erdos1160.SeedFourteenOrder14592
import all Erdos1160.SeedFourteenScreenedInverseFusionRows
import all Erdos1160.SeedFourteenSharedLineRows

/-! # Simple factor exclusions at orders 14400 to 15288 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_14400 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 14400) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order14400_simple_eq_zero.le H he inferInstance

private theorem excluded_14560 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 14560) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order14560_simple_eq_zero.le H he inferInstance

private theorem excluded_14592 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 14592) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_14592.le H he _hns

private theorem excluded_14700 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 14700) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order14700_simple_eq_zero.le H he inferInstance

private theorem excluded_14904 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 14904) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order14904_simple_eq_zero.le H he inferInstance

private theorem excluded_14976 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 14976) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order14976_simple_eq_zero.le H he inferInstance

private theorem excluded_15200 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 15200) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order15200_simple_eq_zero.le H he inferInstance

private theorem excluded_15288 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 15288) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order15288_simple_eq_zero.le H he inferInstance

theorem zeroFactorBlock9_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([14400, 14560, 14592, 14700, 14904, 14976, 15200, 15288].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact excluded_14400 H hns h
  · exact excluded_14560 H hns h
  · exact excluded_14592 H hns h
  · exact excluded_14700 H hns h
  · exact excluded_14904 H hns h
  · exact excluded_14976 H hns h
  · exact excluded_15200 H hns h
  · exact excluded_15288 H hns h

end Erdos1160.SeedFifteen
