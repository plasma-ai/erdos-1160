module

public import Erdos1160.Definitions
import Erdos1160.OrderSeventyTwoNonnormalCount
import Erdos1160.OrderSeventyTwoNormal

/-!
# An upper bound for the number of groups of order seventy-two
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

/-- At most 291 isomorphism classes of groups have order seventy-two. -/
theorem g_seventy_two_le_two_hundred_ninety_one : g 72 ≤ 291 := by
  let P (G : FiniteGrp.{0}) : Prop := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hunion : {G : FiniteGrp.{0} | Nat.card G = 72} =
      {G : FiniteGrp.{0} | Nat.card G = 72 ∧ P G} ∪
        {G : FiniteGrp.{0} | Nat.card G = 72 ∧ ¬ P G} := by
    ext G
    by_cases h : P G <;> simp [h]
  rw [g, hunion, Set.image_union]
  exact (Set.ncard_union_le _ _).trans
    (Nat.add_le_add gWith_normal_nine_seventy_two_le_ninety_eight
      g_seventy_two_nonnormal_three_le_one_hundred_ninety_three)

/-- info: 'Erdos1160.g_seventy_two_le_two_hundred_ninety_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_seventy_two_le_two_hundred_ninety_one

end Erdos1160
