module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order12348SylowOrbits
import all Erdos1160.Order12432Simple
import all Erdos1160.SeedFourteenExcludedSylowRows
import all Erdos1160.SeedFourteenInverseFusionRows
import all Erdos1160.SeedFourteenLinkedNormalizerRows
import all Erdos1160.SeedFourteenOrder12672
import all Erdos1160.SeedFourteenThirteenCycleRows

/-! # Simple factor exclusions at orders 12312 to 12880 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_12312 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 12312) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.inverseFusion_zero_12312.le H he _hns

private theorem excluded_12320 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 12320) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order12320_simple_eq_zero.le H he inferInstance

private theorem excluded_12348 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 12348) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_12348.le H he _hns

private theorem excluded_12432 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 12432) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order12432_simple_eq_zero.le H he inferInstance

private theorem excluded_12636 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 12636) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order12636_simple_eq_zero.le H he inferInstance

private theorem excluded_12640 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 12640) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.inverseFusion_zero_12640.le H he _hns

private theorem excluded_12672 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 12672) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_12672.le H he _hns

private theorem excluded_12880 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 12880) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.repeated_zero_12880.le H he _hns

theorem zeroFactorBlock7_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([12312, 12320, 12348, 12432, 12636, 12640, 12672, 12880].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact excluded_12312 H hns h
  · exact excluded_12320 H hns h
  · exact excluded_12348 H hns h
  · exact excluded_12432 H hns h
  · exact excluded_12636 H hns h
  · exact excluded_12640 H hns h
  · exact excluded_12672 H hns h
  · exact excluded_12880 H hns h

end Erdos1160.SeedFifteen
