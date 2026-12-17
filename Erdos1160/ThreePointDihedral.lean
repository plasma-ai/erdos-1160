module

public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1160

private def rotateThree (i : ZMod 3) : Equiv.Perm (ZMod 3) where
  toFun x := x + i
  invFun x := x - i
  left_inv := by
    intro x
    exact add_sub_cancel_right x i
  right_inv := by
    intro x
    exact sub_add_cancel x i

private def reflectThree (i : ZMod 3) : Equiv.Perm (ZMod 3) where
  toFun x := -x - i
  invFun x := -x - i
  left_inv := by
    intro x
    ring
  right_inv := by
    intro x
    ring

private def dihedralThreeAction : DihedralGroup 3 →* Equiv.Perm (ZMod 3) where
  toFun
    | .r i => rotateThree i
    | .sr i => reflectThree i
  map_one' := by
    rw [DihedralGroup.one_def]
    apply Equiv.ext
    intro x
    exact add_zero x
  map_mul' := by
    rintro (i | i) (j | j) <;> apply Equiv.ext <;> intro x
    · change x + (i + j) = (x + j) + i
      ring
    · change -x - (j - i) = (-x - j) + i
      ring
    · change -x - (i + j) = -(x + j) - i
      ring
    · change x + (j - i) = -(-x - j) - i
      ring

private theorem dihedralThreeAction_injective : Function.Injective dihedralThreeAction := by
  rintro (i | i) (j | j) h
  all_goals
    have h₀ := congrArg (fun f : Equiv.Perm (ZMod 3) => f 0) h
    have h₁ := congrArg (fun f : Equiv.Perm (ZMod 3) => f 1) h
  · exact congrArg DihedralGroup.r (by simpa [dihedralThreeAction, rotateThree] using h₀)
  · have h₀' : i = -j := by simpa [dihedralThreeAction, rotateThree, reflectThree] using h₀
    have h₁' : 1 + i = -(1 : ZMod 3) - j := h₁
    exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) (by linear_combination h₁' - h₀'))
  · have h₀' : -i = j := by simpa [dihedralThreeAction, rotateThree, reflectThree] using h₀
    have h₁' : -(1 : ZMod 3) - i = 1 + j := h₁
    exact False.elim ((by decide : (2 : ZMod 3) ≠ 0) (by linear_combination h₀' - h₁'))
  · have hh : -i = -j := by simpa [dihedralThreeAction, reflectThree] using h₀
    exact congrArg DihedralGroup.sr (neg_injective hh)

/-- The permutation group on three points is the dihedral group of order six. -/
theorem threePointPermMulEquivDihedral : Nonempty (Equiv.Perm (Fin 3) ≃* DihedralGroup 3) := by
  let f := dihedralThreeAction
  have hf := dihedralThreeAction_injective
  have hcard : Nat.card f.range = Nat.card (Equiv.Perm (ZMod 3)) := calc
    _ = Nat.card (DihedralGroup 3) := (Nat.card_congr (Equiv.ofInjective f hf)).symm
    _ = _ := by rw [DihedralGroup.nat_card, Nat.card_perm, Nat.card_zmod]; decide
  have htop : f.range = ⊤ := by
    apply Subgroup.eq_of_le_of_card_ge le_top
    rw [Subgroup.card_top, hcard]
  let e : ZMod 3 ≃ Fin 3 := (Finite.equivFin (ZMod 3)).trans (finCongr (by simp))
  exact ⟨((MulEquiv.ofBijective f ⟨hf, MonoidHom.range_eq_top.mp htop⟩).trans e.permCongrHom).symm⟩

end Erdos1160
