module

public import Erdos1160.KleinSearch
public import Erdos1160.SmallDegreeExclusions

/-! # Simple orders excluded by the involution section -/

@[expose] public section

open Erdos1160.CharacterRows Erdos1160.Klein

namespace Erdos1160.SeedFifteen

private theorem klein_zero {m n : ℕ} (hm : 1 < m) (ho : ¬ 2 ∣ m)
    (hn : n = 4 * m) (hc : sectionTest m (fun _ _ => true) = false) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  apply simple_count_zero_of_false (by omega) (by omega)
  intro G _ _ _ hG hns
  have h := possible_of_simple hm ho (hG.trans hn) hns (fun _ _ => true) (by intros; rfl)
  exact Bool.false_ne_true (hc.symm.trans h.test)

set_option maxHeartbeats 24000000
set_option maxRecDepth 8192

theorem simple_24300_eq_zero : gWith (fun G => IsSimpleGroup G) 24300 = 0 := by
  exact klein_zero (m := 6075) (by decide) (by decide) rfl (by decide +kernel)

theorem simple_18900_eq_zero : gWith (fun G => IsSimpleGroup G) 18900 = 0 := by
  exact klein_zero (m := 4725) (by decide) (by decide) rfl (by decide +kernel)

theorem simple_31500_eq_zero : gWith (fun G => IsSimpleGroup G) 31500 = 0 := by
  exact klein_zero (m := 7875) (by decide) (by decide) rfl (by decide +kernel)

end Erdos1160.SeedFifteen
