module

public import Erdos1160.KleinNormalizer
public import Erdos1160.KleinSearch
public import Erdos1160.SmallDegreeExclusions

/-! # Exclusion of the simple order 29700 -/

@[expose] public section

open Erdos1160.CharacterRows Erdos1160.Klein

namespace Erdos1160.SeedFifteen

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 8192 in
theorem simple_29700_eq_zero : gWith (fun G => IsSimpleGroup G) 29700 = 0 := by
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let keep (k _ : ℕ) := decide (k ≠ 135)
  have h := possible_of_simple (m := 7425) (by decide) (by decide) hG hns keep
    (fun _ _ _ _ S _ _ _ => decide_eq_true (S.not_135 hG))
  have he : sectionTest 7425 keep = false := by unfold keep; decide +kernel
  exact Bool.false_ne_true (he.symm.trans h.test)

end Erdos1160.SeedFifteen
