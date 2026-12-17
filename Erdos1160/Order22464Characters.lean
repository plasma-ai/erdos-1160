module

public import Erdos1160.InverterCases
public import Erdos1160.Order22464MomentSearch
public import Erdos1160.SingleMoments
public import Erdos1160.SmallDegreeExclusions

/-! # The order 22464 and the single row at thirteen -/

@[expose] public section

open Erdos1160.CharacterRows

namespace Erdos1160.SeedFifteen

theorem simple_22464_eq_zero : gWith (fun G => IsSimpleGroup G) 22464 = 0 := by
  classical
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have rows := moment_rows hG hns (by decide) (by decide) (by decide) rfl (by decide)
    thirteen_22464
  have h := rows.single (by decide) rfl degree_one (degree_22464 hG hns)
  exact Bool.false_ne_true (moment_search_22464_eq_false.symm.trans h)

end Erdos1160.SeedFifteen
