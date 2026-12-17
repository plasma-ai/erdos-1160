module

public import Erdos1160.FixedFreeCubeOrderSixteen
public import Erdos1160.GroupExtensionKernelCount

import Mathlib.Tactic.Group

/-!
# The kernel action of a generator in a fixed-free rotation orbit

The relation between the conjugation action of each lift and of its rotated
lift determines the action from its values on one seed per kernel orbit.
-/

@[expose] public section

namespace Erdos1160

open GroupExtension Subgroup

variable {N K L Q : Type*} [Group N] [Group K] [Group L] [Group Q]

private theorem rotated_lift_conjAct (S : GroupExtension N K Q) (r : MulAut K) (a : MulAut N)
    (hinl : ∀ n, r (S.inl n) = S.inl (a n)) (x : K) (n : N) :
    S.conjAct (r x) (a n) = a (S.conjAct x n) := by
  apply S.inl_injective
  have he := congrArg r (S.inl_conjAct_comm (e := x) (n := n))
  rw [hinl, map_mul, map_mul, map_inv, hinl] at he
  rw [S.inl_conjAct_comm, he]

private theorem lift_conjAct_on_second_rotation (S : GroupExtension N K Q)
    (r : MulAut K) (a : MulAut N) (hinl : ∀ n, r (S.inl n) = S.inl (a n))
    (hcomm : ∀ x, Commute x (r x)) (x : K) (n : N) :
    S.conjAct x (a (a n)) = (a n)⁻¹ * (a (a n) * a (S.conjAct x n)) := by
  have h (v : N) : v * S.conjAct x (a v) = a v * S.conjAct (r x) v := by
    apply S.inl_injective
    apply mul_right_cancel (b := x * r x)
    calc
      S.inl (v * S.conjAct x (a v)) * (x * r x) =
          (S.inl v * x) * (S.inl (a v) * r x) := by
        rw [map_mul, S.inl_conjAct_comm]
        group
      _ = (S.inl (a v) * r x) * (S.inl v * x) := by
        simpa only [map_mul, hinl] using (hcomm (S.inl v * x)).eq
      _ = S.inl (a v * S.conjAct (r x) v) * (x * r x) := by
        rw [(hcomm x).eq, map_mul, S.inl_conjAct_comm]
        group
  have hv := h (a n)
  rw [rotated_lift_conjAct S r a hinl] at hv
  calc
    S.conjAct x (a (a n)) = (a n)⁻¹ * (a n * S.conjAct x (a (a n))) := by group
    _ = _ := by rw [hv]

/-- A lift action agreeing on the seeds agrees on every element of the kernel. -/
theorem lift_conjAct_eq_of_rotation_seeds [Finite N] {I : Type*}
    (S : GroupExtension N K Q) (T : GroupExtension N L Q) (r : MulAut K) (s : MulAut L)
    (a : MulAut N) (ha : a ^ 3 = 1) (hfree : ∀ n, a n = n → n = 1)
    (hS : ∀ n, r (S.inl n) = S.inl (a n)) (hT : ∀ n, s (T.inl n) = T.inl (a n))
    (hcommS : ∀ x, Commute x (r x)) (hcommT : ∀ y, Commute y (s y))
    (z : I → N) (hgen : closure (Set.range z ∪ Set.range (a ∘ z)) = ⊤)
    (x : K) (y : L) (he : ∀ i, S.conjAct x (z i) = T.conjAct y (z i)) :
    S.conjAct x = T.conjAct y := by
  have h₂ (i : I) : S.conjAct x (a (a (z i))) = T.conjAct y (a (a (z i))) := by
    rw [lift_conjAct_on_second_rotation S r a hS hcommS,
      lift_conjAct_on_second_rotation T s a hT hcommT, he]
  have h₁ (i : I) : S.conjAct x (a (z i)) = T.conjAct y (a (z i)) := by
    have hnorm := eq_inv_of_mul_eq_one_right
      (mul_apply_mul_apply_apply_eq_one_of_fixed_free_cube a ha hfree (z i))
    have hrewrite : a (z i) = (z i)⁻¹ * (a (a (z i)))⁻¹ := by
      apply mul_left_cancel (a := z i)
      rw [hnorm]
      group
    rw [hrewrite, map_mul, map_mul, map_inv, map_inv, map_inv, map_inv, he, h₂]
  have hhom : (S.conjAct x).toMonoidHom = (T.conjAct y).toMonoidHom := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact he i
    · exact h₁ i
  exact MulEquiv.ext (fun n => DFunLike.congr_fun hhom n)

end Erdos1160

/-- info: 'Erdos1160.lift_conjAct_eq_of_rotation_seeds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.lift_conjAct_eq_of_rotation_seeds
