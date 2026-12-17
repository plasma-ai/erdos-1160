module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order11628Simple
import all Erdos1160.Order11700Simple
import all Erdos1160.Order12240Simple
import all Erdos1160.SeedFourteenElevenThreeRows
import all Erdos1160.SeedFourteenExcludedSylowRows
import all Erdos1160.SeedFourteenInverseFusionRows
import all Erdos1160.SeedFourteenPrimeSuccessorExclusions

/-! # Simple factor exclusions at orders 11232 to 12240 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_11232 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 11232) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order11232_simple_eq_zero.le H he inferInstance

private theorem excluded_11448 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 11448) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order11448_simple_eq_zero.le H he inferInstance

private theorem excluded_11628 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 11628) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order11628_simple_eq_zero.le H he inferInstance

private theorem excluded_11700 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 11700) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order11700_simple_eq_zero.le H he inferInstance

private theorem excluded_11704 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 11704) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.repeated_zero_11704.le H he _hns

private theorem excluded_11856 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 11856) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.inverseFusion_zero_11856.le H he _hns

private theorem excluded_12144 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 12144) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order12144_simple_eq_zero.le H he inferInstance

private theorem excluded_12240 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 12240) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order12240_simple_eq_zero.le H he inferInstance

theorem zeroFactorBlock6_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([11232, 11448, 11628, 11700, 11704, 11856, 12144, 12240].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact excluded_11232 H hns h
  · exact excluded_11448 H hns h
  · exact excluded_11628 H hns h
  · exact excluded_11700 H hns h
  · exact excluded_11704 H hns h
  · exact excluded_11856 H hns h
  · exact excluded_12144 H hns h
  · exact excluded_12240 H hns h

end Erdos1160.SeedFifteen
