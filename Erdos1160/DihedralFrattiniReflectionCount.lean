module

public import Erdos1160.DihedralFixedSquare
public import Erdos1160.FrattiniInvolutionLift
import Mathlib.Tactic.Group

/-!
# Counting dihedral extensions by involutive Frattini actions

The action of a normalized reflection lift is involutive on the
Frattini quotient. Its square is fixed by the rotation.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory GroupExtension

/-- A fixed rotation gives at most one extension for each reflection action
and rotation-fixed square. The reflection action is involutive on the
Frattini quotient. -/
theorem gWith_dihedral_fixed_rotation_frattini_le (N : Type) [Group N] [Finite N]
    (hN : IsPGroup 2 N) (a : MulAut N) :
    gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3),
      ∃ d : S.DihedralLifts, S.conjAct d.rotation = a) (Nat.card N * 6) ≤
      Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} *
        Nat.card {x : N // a x = x} := by
  classical
  let P (E : FiniteGrp.{0}) := ∃ S : GroupExtension N E (DihedralGroup 3),
    ∃ d : S.DihedralLifts, S.conjAct d.rotation = a
  let X := classesWith P (Nat.card N * 6)
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension N (E x) (DihedralGroup 3) := (hrep x).choose_spec.1.choose
  let d (x : X) : (S x).DihedralLifts := (hrep x).choose_spec.1.choose_spec.choose
  have hr (x : X) : (S x).conjAct (d x).rotation = a :=
    (hrep x).choose_spec.1.choose_spec.choose_spec
  let J := {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b}
  let F := {x : N // a x = x}
  have hreflection (x : X) :
      (frattiniQuotientMulAut N ((S x).conjAct (d x).reflection)) ^ 2 = 1 ∧
        (S x).conjAct (d x).reflection * a = a⁻¹ * (S x).conjAct (d x).reflection := by
    constructor
    · apply frattiniQuotientMulAut_extension_lift_sq_eq_one hN
      rw [(d x).rightHom_reflection, sq, DihedralGroup.sr_mul_self]
    · have h := congrArg (S x).conjAct (d x).conjugation
      rw [map_mul, map_mul, map_inv, map_inv, hr] at h
      exact mul_inv_eq_iff_eq_mul.mp h
  let code (x : X) : J × F :=
    (⟨(S x).conjAct (d x).reflection, hreflection x⟩, ⟨(d x).square, (hr x) ▸ (d x).rotation_fixes_square⟩)
  have hinj : Function.Injective code := by
    intro x y hxy
    have he := (d x).mulEquiv_of_same_data (d y) ((hr x).trans (hr y).symm)
      (congrArg (fun v : J × F => v.1.val) hxy) (congrArg (fun v : J × F => v.2.val) hxy)
    apply Subtype.ext
    exact (hrep x).choose_spec.2.symm.trans (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (J × F) := Nat.card_le_card_of_injective code hinj
    _ = _ := Nat.card_prod _ _

/--
info: 'Erdos1160.gWith_dihedral_fixed_rotation_frattini_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_dihedral_fixed_rotation_frattini_le

end Erdos1160
