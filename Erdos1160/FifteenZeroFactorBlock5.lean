module

public import Erdos1160.FifteenProperFactorInventory
import all Erdos1160.Order10800Simple
import all Erdos1160.SeedFourteenCrossSylowRows
import all Erdos1160.SeedFourteenElevenThreeCatalogue
import all Erdos1160.SeedFourteenExcludedSylowRows
import all Erdos1160.SeedFourteenScreenedInverseFusionRows
import all Erdos1160.SeedFourteenSharedLineRows
import all Erdos1160.SeedFourteenSharedSylowActions
import all Erdos1160.SeedFourteenTwicePrimeSylowRows

/-! # Simple factor exclusions at orders 10472 to 11100 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFifteen

private theorem excluded_10472 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 10472) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.repeated_zero_10472.le H he _hns

private theorem excluded_10500 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 10500) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order10500_simple_eq_zero.le H he inferInstance

private theorem excluded_10584 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 10584) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order10584_simple_eq_zero.le H he inferInstance

private theorem excluded_10692 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 10692) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.nonsolvable_zero_10692.le H he _hns

private theorem excluded_10800 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 10800) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order10800_simple_eq_zero.le H he inferInstance

private theorem excluded_11016 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 11016) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order11016_simple_eq_zero.le H he inferInstance

private theorem excluded_11088 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 11088) : False := by
  exact false_of_empty_count _
    Erdos1160.SeedFourteen.gWith_order11088_simple_eq_zero.le H he inferInstance

private theorem excluded_11100 (H : FiniteGrp.{0}) [IsSimpleGroup H]
    (_hns : ¬ Group.IsSolvable H) (he : Nat.card H = 11100) : False := by
  exact false_of_empty_count _ SeedFourteen.gWith_order11100_simple_eq_zero.le H he inferInstance

theorem zeroFactorBlock5_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hns : ¬ Group.IsSolvable H)
    (hm : Nat.card H ∈
      ([10472, 10500, 10584, 10692, 10800, 11016, 11088, 11100].toFinset : Finset ℕ)) : False := by
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h
  · exact excluded_10472 H hns h
  · exact excluded_10500 H hns h
  · exact excluded_10584 H hns h
  · exact excluded_10692 H hns h
  · exact excluded_10800 H hns h
  · exact excluded_11016 H hns h
  · exact excluded_11088 H hns h
  · exact excluded_11100 H hns h

end Erdos1160.SeedFifteen
