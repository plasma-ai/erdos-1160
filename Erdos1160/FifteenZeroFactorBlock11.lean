module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order16320Simple

/-! # Simple factor exclusions at order 16320 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_16320 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 16320) : False := by
  exact false_of_empty_count _ gWith_order16320_simple_eq_zero.le H he inferInstance

theorem zeroFactorBlock11_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([16320].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  exact excluded_16320 H hns hm

end Erdos1160.SeedFifteen
