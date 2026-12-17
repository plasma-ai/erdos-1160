module

public import Erdos1160.Order12960MaximalMark
public import Erdos1160.Order12960OuterOrbitCount
public import Erdos1160.Order12960ProperLifts
import Mathlib.Data.Fin.VecNotation

/-! # The nonsolvable count at order 12960 -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

theorem nonsolvable_order12960_le :
    gWith (fun G => ¬ Group.IsSolvable G) 12960 ≤ 1167203592310428709289612515361297371 := by
  have hmark := Order12960.gWith_hasIndexFortyMark_le
  let X : Fin 2 → FiniteGrp.{0} → Prop := ![Order12960.HasSmallAction, Order12960.HasIndexFortyMark]
  have hcover := Higman.gWith_le_sum_of_order_cover X (n := 12960) (P := fun G => IsSimpleGroup G) (by
    intro G hG hi
    let : IsSimpleGroup G := hi
    by_cases ha : Order12960.HasSmallAction G
    · exact ⟨0, ha⟩
    · exact ⟨1, hi, Order12960.exists_index_forty_marker G hG ha⟩)
  simp only [X, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hcover
  have hsimple := hcover.trans (Nat.add_le_add Order12960.small_action_count hmark)
  exact nonsolvable_order12960_le_simple_add.trans
    ((Nat.add_le_add_right hsimple _).trans_eq (by decide +kernel))

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_order12960_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_order12960_le
