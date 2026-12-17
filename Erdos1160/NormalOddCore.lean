module

public import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Preorder.Finite

/-!
# The largest normal subgroup of odd order
-/

@[expose] public section

namespace Erdos1160

/-- Every finite group has a normal subgroup of odd order containing every
normal subgroup of odd order. -/
theorem exists_largest_normal_odd_subgroup {Q : Type*} [Group Q] [Finite Q] :
    ∃ H : Subgroup Q, H.Normal ∧ Odd (Nat.card H) ∧
      ∀ D : Subgroup Q, D.Normal → Odd (Nat.card D) → D ≤ H := by
  let A : Set (Subgroup Q) := {H | H.Normal ∧ Odd (Nat.card H)}
  have hne : A.Nonempty := ⟨⊥, inferInstance, by rw [Subgroup.card_bot]; decide⟩
  obtain ⟨H, hmax⟩ := (Set.toFinite A).exists_maximal hne
  have hH : H.Normal ∧ Odd (Nat.card H) := hmax.prop
  let : H.Normal := hH.1
  refine ⟨H, hH.1, hH.2, fun D hDn hDodd => ?_⟩
  let : D.Normal := hDn
  have hindex : Odd (H.relIndex D) := hDodd.of_dvd_nat (H.relIndex_dvd_card D)
  have hsize := H.relIndex_mul_card (H ⊔ D)
  rw [Subgroup.relIndex_sup_left, inf_of_le_left le_sup_left] at hsize
  have hsup : H ⊔ D ∈ A := ⟨inferInstance, hsize ▸ hindex.mul hH.2⟩
  exact le_sup_right.trans (hmax.le_of_ge hsup le_sup_left)

end Erdos1160

/-- info: 'Erdos1160.exists_largest_normal_odd_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_largest_normal_odd_subgroup
