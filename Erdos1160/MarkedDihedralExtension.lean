module

public import Erdos1160.MarkedReflection
public import Erdos1160.DihedralRotatingReflectionCount
import all Erdos1160.DihedralRotatingReflectionCount
import all Erdos1160.DihedralExtensionCount
import Mathlib.Tactic.Group

/-! # Both lifts fix the square of the reflection -/

@[expose] public section

open CategoryTheory GroupExtension

namespace GroupExtension.DihedralLifts

variable {N E : Type*} [Group N] [Group E]
variable {S : GroupExtension N E (DihedralGroup 3)}

theorem reflection_fixes_square (d : S.DihedralLifts) :
    S.conjAct d.reflection d.square = d.square := by
  apply S.inl_injective
  rw [S.inl_conjAct_comm, d.inl_square]
  group

end GroupExtension.DihedralLifts

namespace Erdos1160

/-- Each extension with a fixed rotation action of order three has three
distinct choices in the code of reflection actions and fixed squares. -/
theorem three_mul_marked_reflections_le (N : Type) [Group N] [Finite N]
    (hN : IsPGroup 2 N) (a : MulAut N) (ha : orderOf a = 3) :
    3 * gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3),
      ∃ d : S.DihedralLifts, S.conjAct d.rotation = a) (Nat.card N * 6) ≤
      Nat.card (MarkedReflection a) := by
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
  have hreflection (x : X) (i : Fin 3) :
      (frattiniQuotientMulAut N ((T x i).conjAct (u x i).reflection)) ^ 2 = 1 ∧
        (T x i).conjAct (u x i).reflection * a = a⁻¹ * (T x i).conjAct (u x i).reflection := by
    constructor
    · apply frattiniQuotientMulAut_extension_lift_sq_eq_one hN
      rw [(u x i).rightHom_reflection, sq, DihedralGroup.sr_mul_self]
    · have h := congrArg (T x i).conjAct (u x i).conjugation
      rw [map_mul, map_mul, map_inv, map_inv, hrot] at h
      exact mul_inv_eq_iff_eq_mul.mp h
  let code (v : X × Fin 3) : MarkedReflection a :=
    ⟨⟨(T v.1 v.2).conjAct (u v.1 v.2).reflection, (u v.1 v.2).square⟩,
      (hreflection v.1 v.2).1, (hreflection v.1 v.2).2,
      (hrot v.1 v.2) ▸ (u v.1 v.2).rotation_fixes_square,
      (u v.1 v.2).reflection_fixes_square⟩
  have hcode (x : X) (i : Fin 3) :
      (code (x, i)).val.1 = (S x).conjAct (d x).reflection * a ^ i.val := by
    change (DihedralLifts.shiftReflectionExtension (S x) i).conjAct
      ((d x).reflection * (d x).rotation ^ i.val) = _
    rw [DihedralLifts.shiftReflectionExtension_conjAct, map_mul, map_pow, hr]
  have hinj : Function.Injective code := by
    rintro ⟨x, i⟩ ⟨y, j⟩ hxy
    have he := (u x i).mulEquiv_of_same_data (u y j) ((hrot x i).trans (hrot y j).symm)
      (congrArg (fun v : MarkedReflection a => v.val.1) hxy)
      (congrArg (fun v : MarkedReflection a => v.val.2) hxy)
    have h : x = y :=
      Subtype.ext ((hrep x).choose_spec.2.symm.trans
        (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2))
    subst y
    have hpow := congrArg (fun v : MarkedReflection a => v.val.1) hxy
    rw [hcode, hcode] at hpow
    have hi : i.val ∈ Set.Iio (orderOf a) := ha.symm ▸ i.isLt
    have hj : j.val ∈ Set.Iio (orderOf a) := ha.symm ▸ j.isLt
    exact congrArg (fun k : Fin 3 => (x, k))
      (Fin.ext (pow_injOn_Iio_orderOf hi hj (mul_left_cancel hpow)))
  calc
    _ = Nat.card (X × Fin 3) := by
      rw [Nat.card_prod, Nat.card_fin, mul_comm]
      rfl
    _ ≤ Nat.card (MarkedReflection a) := Nat.card_le_card_of_injective code hinj

end Erdos1160

/-- info: 'Erdos1160.three_mul_marked_reflections_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.three_mul_marked_reflections_le
