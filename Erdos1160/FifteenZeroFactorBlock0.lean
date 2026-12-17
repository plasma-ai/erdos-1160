module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order2808Solvable
import all Erdos1160.Order3168Solvable
import all Erdos1160.Order3648Solvable
import all Erdos1160.Order3744Solvable
import all Erdos1160.Order4320SimpleCount
import all Erdos1160.Order4928Simple
import all Erdos1160.Order5148Solvable
import all Erdos1160.Order5460Simple

/-! # Simple factor exclusions at orders 2808 to 5460 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_2808 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 2808) : False := by
  exact false_of_empty_count _ gWith_order2808_nonsolvable_eq_zero.le H he _hns

private theorem excluded_3168 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 3168) : False := by
  exact false_of_empty_count _ gWith_order3168_nonsolvable_eq_zero.le H he _hns

private theorem excluded_3648 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 3648) : False := by
  exact false_of_empty_count _ gWith_order3648_nonsolvable_eq_zero.le H he _hns

private theorem excluded_3744 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 3744) : False := by
  exact false_of_empty_count _ gWith_order3744_nonsolvable_eq_zero.le H he _hns

private theorem excluded_4320 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 4320) : False := by
  exact false_of_empty_count _ gWith_order4320_simple_eq_zero.le H he inferInstance

private theorem excluded_4928 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 4928) : False := by
  exact false_of_empty_count _ gWith_order4928_nonabelian_simple_eq_zero.le H he
    ⟨inferInstance, fun hh =>
      _hns (IsSimpleGroup.comm_iff_isSolvable.mp (isMulCommutative_iff.mp hh))⟩

private theorem excluded_5148 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 5148) : False := by
  exact false_of_empty_count _ gWith_order5148_nonsolvable_eq_zero.le H he _hns

private theorem excluded_5460 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 5460) : False := by
  exact false_of_empty_count _ gWith_order5460_nonabelian_simple_eq_zero.le H he
    ⟨inferInstance, fun hh =>
      _hns (IsSimpleGroup.comm_iff_isSolvable.mp (isMulCommutative_iff.mp hh))⟩

theorem zeroFactorBlock0_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([2808, 3168, 3648, 3744, 4320, 4928, 5148, 5460].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact excluded_2808 H hns h
  · exact excluded_3168 H hns h
  · exact excluded_3648 H hns h
  · exact excluded_3744 H hns h
  · exact excluded_4320 H hns h
  · exact excluded_4928 H hns h
  · exact excluded_5148 H hns h
  · exact excluded_5460 H hns h

end Erdos1160.SeedFifteen
