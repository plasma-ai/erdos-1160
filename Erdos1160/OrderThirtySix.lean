module

public import Erdos1160.Definitions
import Erdos1160.OrderThirtySixNormal
import Erdos1160.OrderThirtySixNonnormalThree

/-!
# An upper bound for the number of groups of order thirty-six

The classes arise from groups with a normal subgroup of order nine and
from groups with four Sylow three subgroups.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

/-- At most fifty isomorphism classes of groups have order thirty-six. -/
theorem g_thirty_six_le_fifty : g 36 ≤ 50 := by
  let P (G : FiniteGrp.{0}) : Prop := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hunion : {G : FiniteGrp.{0} | Nat.card G = 36} =
      {G : FiniteGrp.{0} | Nat.card G = 36 ∧ P G} ∪
        {G : FiniteGrp.{0} | Nat.card G = 36 ∧ ¬ P G} := by
    ext G
    by_cases h : P G <;> simp [h]
  rw [g, hunion, Set.image_union]
  exact (Set.ncard_union_le _ _).trans
    (Nat.add_le_add gWith_normal_nine_le_thirty_eight g_thirty_six_nonnormal_three_le_twelve)

/-- info: 'Erdos1160.g_thirty_six_le_fifty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_thirty_six_le_fifty

end Erdos1160
