module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order15876Simple
import all Erdos1160.Order15960Simple
import all Erdos1160.Order16020Simple
import all Erdos1160.Order16200Simple
import all Erdos1160.SeedFourteenCrossSylowRows
import all Erdos1160.SeedFourteenExcludedSylowRows
import all Erdos1160.SeedFourteenLinkedNormalizerRows
import all Erdos1160.SeedFourteenOrder15444

/-! # Simple factor exclusions at orders 15312 to 16200 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_15312 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 15312) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order15312_simple_eq_zero.le H he inferInstance

private theorem excluded_15444 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 15444) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_15444.le H he _hns

private theorem excluded_15680 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 15680) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_15680.le H he _hns

private theorem excluded_15708 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 15708) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.repeated_zero_15708.le H he _hns

private theorem excluded_15876 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 15876) : False := by
  exact false_of_empty_count _ gWith_order15876_simple_eq_zero.le H he inferInstance

private theorem excluded_15960 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 15960) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order15960_simple_eq_zero.le H he inferInstance

private theorem excluded_16020 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 16020) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order16020_simple_eq_zero.le H he inferInstance

private theorem excluded_16200 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 16200) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order16200_simple_eq_zero.le H he inferInstance

theorem zeroFactorBlock10_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([15312, 15444, 15680, 15708, 15876, 15960, 16020, 16200].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact excluded_15312 H hns h
  · exact excluded_15444 H hns h
  · exact excluded_15680 H hns h
  · exact excluded_15708 H hns h
  · exact excluded_15876 H hns h
  · exact excluded_15960 H hns h
  · exact excluded_16020 H hns h
  · exact excluded_16200 H hns h

end Erdos1160.SeedFifteen
