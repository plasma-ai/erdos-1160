module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order5472Solvable
import all Erdos1160.Order6336SimpleObstruction
import all Erdos1160.Order6600SimpleObstruction
import all Erdos1160.Order6864Simple
import all Erdos1160.Order7296Solvable
import all Erdos1160.Order7488Solvable
import all Erdos1160.Order8160Simple
import all Erdos1160.SeedFourteenInverseFusionRows

/-! # Simple factor exclusions at orders 5472 to 8288 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_5472 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 5472) : False := by
  exact false_of_empty_count _ gWith_order5472_nonsolvable_eq_zero.le H he _hns

private theorem excluded_6336 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 6336) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedThirteen.gWith_order6336_simple_eq_zero.le H he inferInstance

private theorem excluded_6600 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 6600) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedThirteen.gWith_order6600_simple_eq_zero.le H he inferInstance

private theorem excluded_6864 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 6864) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedThirteen.gWith_order6864_simple_eq_zero.le H he inferInstance

private theorem excluded_7296 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 7296) : False := by
  exact false_of_empty_count _ gWith_order7296_nonsolvable_eq_zero.le H he _hns

private theorem excluded_7488 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 7488) : False := by
  exact false_of_empty_count _ gWith_order7488_nonsolvable_eq_zero.le H he _hns

private theorem excluded_8160 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 8160) : False := by
  exact false_of_empty_count _ gWith_order8160_simple_eq_zero.le H he inferInstance

private theorem excluded_8288 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 8288) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.inverseFusion_zero_8288.le H he _hns

theorem zeroFactorBlock1_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([5472, 6336, 6600, 6864, 7296, 7488, 8160, 8288].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact excluded_5472 H hns h
  · exact excluded_6336 H hns h
  · exact excluded_6600 H hns h
  · exact excluded_6864 H hns h
  · exact excluded_7296 H hns h
  · exact excluded_7488 H hns h
  · exact excluded_8160 H hns h
  · exact excluded_8288 H hns h

end Erdos1160.SeedFifteen
