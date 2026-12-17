module

public import Erdos1160.DihedralFrattiniReflectionCount

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# The three reflection choices for a fixed nontrivial rotation

Changing the reflected generator of the dihedral quotient gives three
distinct reflection actions in the kernel chart of each extension.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

namespace DihedralLifts

private def shiftReflection (j : ZMod 3) : DihedralGroup 3 ≃* DihedralGroup 3 where
  toFun
    | .r i => .r i
    | .sr i => .sr (i + j)
  invFun
    | .r i => .r i
    | .sr i => .sr (i - j)
  left_inv := fun x => by cases x <;> simp
  right_inv := fun x => by cases x <;> simp
  map_mul' := fun x y => by
    cases x <;> cases y
    · rfl
    · simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr.injEq]
      ring
    · simp only [DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
      ring
    · simp only [DihedralGroup.sr_mul_sr, DihedralGroup.r.injEq]
      ring

private def shiftReflectionExtension {N E : Type*} [Group N] [Group E]
    (S : GroupExtension N E (DihedralGroup 3)) (i : Fin 3) :
    GroupExtension N E (DihedralGroup 3) where
  inl := S.inl
  rightHom := (shiftReflection (-(i.val : ZMod 3))).toMonoidHom.comp S.rightHom
  inl_injective := S.inl_injective
  range_inl_eq_ker_rightHom := by
    rw [S.range_inl_eq_ker_rightHom, MonoidHom.ker_comp_of_injective _ _ (shiftReflection _).injective]
  rightHom_surjective := (shiftReflection _).surjective.comp S.rightHom_surjective

private theorem shiftReflectionExtension_conjAct {N E : Type*} [Group N] [Group E]
    (S : GroupExtension N E (DihedralGroup 3)) (i : Fin 3) (x : E) :
    (shiftReflectionExtension S i).conjAct x = S.conjAct x := by
  apply MulEquiv.ext
  intro z
  apply S.inl_injective
  exact ((shiftReflectionExtension S i).inl_conjAct_comm (e := x) (n := z)).trans
    S.inl_conjAct_comm.symm

private def shift {N E : Type*} [Group N] [Group E]
    {S : GroupExtension N E (DihedralGroup 3)} (d : S.DihedralLifts) (i : Fin 3) :
    (shiftReflectionExtension S i).DihedralLifts where
  rotation := d.rotation
  reflection := d.reflection * d.rotation ^ i.val
  rightHom_rotation := by
    change shiftReflection _ (S.rightHom d.rotation) = _
    rw [d.rightHom_rotation]
    rfl
  rightHom_reflection := by
    change shiftReflection _ (S.rightHom (d.reflection * d.rotation ^ i.val)) = _
    rw [map_mul, map_pow, d.rightHom_reflection, d.rightHom_rotation,
      DihedralGroup.r_one_pow, DihedralGroup.sr_mul_r, zero_add]
    change DihedralGroup.sr ((i.val : ZMod 3) + -(i.val : ZMod 3)) = .sr 0
    rw [add_neg_cancel]
  rotation_cube := d.rotation_cube
  conjugation := by
    have h : Commute (d.rotation ^ i.val) d.rotation := (Commute.refl d.rotation).pow_left i.val
    calc
      _ = d.reflection * (d.rotation ^ i.val * d.rotation * (d.rotation ^ i.val)⁻¹) * d.reflection⁻¹ := by
        rw [mul_inv_rev]
        group
      _ = d.reflection * d.rotation * d.reflection⁻¹ := by rw [h.eq, mul_inv_cancel_right]
      _ = _ := d.conjugation

end DihedralLifts

/-- Each extension with a fixed rotation action of order three has three
distinct choices in the code of reflection actions and fixed squares. -/
theorem three_mul_gWith_dihedral_fixed_rotation_frattini_le (N : Type) [Group N] [Finite N]
    (hN : IsPGroup 2 N) (a : MulAut N) (ha : orderOf a = 3) :
    3 * gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3),
      ∃ d : S.DihedralLifts, S.conjAct d.rotation = a) (Nat.card N * 6) ≤
      Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} *
        Nat.card {x : N // a x = x} := by
  classical
  let P (E : FiniteGrp.{0}) := ∃ S : GroupExtension N E (DihedralGroup 3),
    ∃ d : S.DihedralLifts, S.conjAct d.rotation = a
  let X := classesWith P (Nat.card N * 6)
  let : Finite X := (classesWith_finite P (Nat.card N * 6)).to_subtype
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension N (E x) (DihedralGroup 3) := (hrep x).choose_spec.1.choose
  let d (x : X) : (S x).DihedralLifts := (hrep x).choose_spec.1.choose_spec.choose
  have hr (x : X) : (S x).conjAct (d x).rotation = a :=
    (hrep x).choose_spec.1.choose_spec.choose_spec
  let T (x : X) (i : Fin 3) := DihedralLifts.shiftReflectionExtension (S x) i
  let u (x : X) (i : Fin 3) : (T x i).DihedralLifts := DihedralLifts.shift (d x) i
  have hrot (x : X) (i : Fin 3) : (T x i).conjAct (u x i).rotation = a :=
    (DihedralLifts.shiftReflectionExtension_conjAct (S x) i (d x).rotation).trans (hr x)
  let J := {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b}
  let F := {x : N // a x = x}
  have hreflection (x : X) (i : Fin 3) :
      (frattiniQuotientMulAut N ((T x i).conjAct (u x i).reflection)) ^ 2 = 1 ∧
        (T x i).conjAct (u x i).reflection * a = a⁻¹ * (T x i).conjAct (u x i).reflection := by
    constructor
    · apply frattiniQuotientMulAut_extension_lift_sq_eq_one hN
      rw [(u x i).rightHom_reflection, sq, DihedralGroup.sr_mul_self]
    · have h := congrArg (T x i).conjAct (u x i).conjugation
      rw [map_mul, map_mul, map_inv, map_inv, hrot] at h
      exact mul_inv_eq_iff_eq_mul.mp h
  let code (v : X × Fin 3) : J × F :=
    (⟨(T v.1 v.2).conjAct (u v.1 v.2).reflection, hreflection v.1 v.2⟩,
      ⟨(u v.1 v.2).square, (hrot v.1 v.2) ▸ (u v.1 v.2).rotation_fixes_square⟩)
  have hcode (x : X) (i : Fin 3) :
      (code (x, i)).1.val = (S x).conjAct (d x).reflection * a ^ i.val := by
    change (DihedralLifts.shiftReflectionExtension (S x) i).conjAct
      ((d x).reflection * (d x).rotation ^ i.val) = _
    rw [DihedralLifts.shiftReflectionExtension_conjAct, map_mul, map_pow, hr]
  have hinj : Function.Injective code := by
    rintro ⟨x, i⟩ ⟨y, j⟩ hxy
    have he := (u x i).mulEquiv_of_same_data (u y j) ((hrot x i).trans (hrot y j).symm)
      (congrArg (fun v : J × F => v.1.val) hxy) (congrArg (fun v : J × F => v.2.val) hxy)
    have h : x = y :=
      Subtype.ext ((hrep x).choose_spec.2.symm.trans (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2))
    subst y
    have hpow := congrArg (fun v : J × F => v.1.val) hxy
    rw [hcode, hcode] at hpow
    have hi : i.val ∈ Set.Iio (orderOf a) := ha.symm ▸ i.isLt
    have hj : j.val ∈ Set.Iio (orderOf a) := ha.symm ▸ j.isLt
    exact congrArg (fun k : Fin 3 => (x, k))
      (Fin.ext (pow_injOn_Iio_orderOf hi hj (mul_left_cancel hpow)))
  calc
    _ = Nat.card (X × Fin 3) := by
      rw [Nat.card_prod, Nat.card_fin, mul_comm]
      rfl
    _ ≤ Nat.card (J × F) := Nat.card_le_card_of_injective code hinj
    _ = _ := Nat.card_prod _ _

end Erdos1160

/-- info: 'Erdos1160.three_mul_gWith_dihedral_fixed_rotation_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.three_mul_gWith_dihedral_fixed_rotation_frattini_le
