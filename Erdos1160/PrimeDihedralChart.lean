module

public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Group

/-!
# Extension charts over dihedral quotients

When the rotation relation holds on its lift and the reflection lift inverts it,
rotation powers and their reflection translates give the section values.
The only factor correction is the square of the reflection lift. Thus the two conjugation
actions and that square determine the isomorphism class of the extension group.
-/

@[expose] public section

namespace GroupExtension

variable {N E E' : Type*} [Group N] [Group E] [Group E']
variable {p : ℕ}

/-- Lifts satisfying the rotation and inversion relations. -/
structure DihedralPrimeLifts (S : GroupExtension N E (DihedralGroup p)) where
  rotation : E
  reflection : E
  rightHom_rotation : S.rightHom rotation = .r 1
  rightHom_reflection : S.rightHom reflection = .sr 0
  rotation_power : rotation ^ p = 1
  conjugation : reflection * rotation * reflection⁻¹ = rotation⁻¹

namespace DihedralPrimeLifts

variable [NeZero p]

variable {S : GroupExtension N E (DihedralGroup p)}
variable {S' : GroupExtension N E' (DihedralGroup p)}

private theorem rotation_pow_add (d : S.DihedralPrimeLifts) (i j : ZMod p) :
    d.rotation ^ (i + j).val = d.rotation ^ i.val * d.rotation ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ d.rotation_power).symm

private theorem rotation_pow_neg (d : S.DihedralPrimeLifts) (i : ZMod p) :
    d.rotation ^ (-i).val = (d.rotation ^ i.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← d.rotation_pow_add, neg_add_cancel, ZMod.val_zero, pow_zero]

omit [NeZero p] in
private theorem pow_mul_reflection (d : S.DihedralPrimeLifts) (n : ℕ) :
    d.rotation ^ n * d.reflection = d.reflection * (d.rotation ^ n)⁻¹ := by
  have h : d.rotation * d.reflection = d.reflection * d.rotation⁻¹ := by
    calc
      _ = d.rotation * (d.reflection * d.rotation * d.reflection⁻¹) * d.reflection *
          d.rotation⁻¹ := by group
      _ = _ := by rw [d.conjugation]; group
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = d.rotation ^ n * (d.rotation * d.reflection) := by rw [pow_succ, mul_assoc]
      _ = d.reflection * (d.rotation ^ n)⁻¹ * d.rotation⁻¹ := by rw [h, ← mul_assoc, ih]
      _ = _ := by rw [pow_succ', mul_inv_rev, mul_assoc]

private theorem rotation_mul_reflection (d : S.DihedralPrimeLifts) (i : ZMod p) :
    d.rotation ^ i.val * d.reflection = d.reflection * d.rotation ^ (-i).val := by
  rw [d.rotation_pow_neg, d.pow_mul_reflection]

/-- Use the standard rotation and reflection normal forms as section values. -/
def toSection (d : S.DihedralPrimeLifts) : S.Section where
  toFun
    | .r i => d.rotation ^ i.val
    | .sr i => d.reflection * d.rotation ^ i.val
  rightInverse_rightHom := by
    intro g
    cases g with
    | r i =>
      change S.rightHom (d.rotation ^ i.val) = _
      rw [map_pow, d.rightHom_rotation, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    | sr i =>
      change S.rightHom (d.reflection * d.rotation ^ i.val) = _
      rw [map_mul, map_pow, d.rightHom_reflection, d.rightHom_rotation,
        DihedralGroup.r_one_pow, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add]

@[simp]
theorem section_r (d : S.DihedralPrimeLifts) (i : ZMod p) : d.toSection (.r i) = d.rotation ^ i.val := rfl

@[simp]
theorem section_sr (d : S.DihedralPrimeLifts) (i : ZMod p) :
    d.toSection (.sr i) = d.reflection * d.rotation ^ i.val := rfl

@[simp]
theorem section_one (d : S.DihedralPrimeLifts) : d.toSection 1 = 1 := by
  rw [DihedralGroup.one_def, section_r, ZMod.val_zero, pow_zero]

/-- The square of the reflection lift as an element of the kernel. -/
noncomputable def square (d : S.DihedralPrimeLifts) : N :=
  Function.invFun S.inl (d.reflection ^ 2)

omit [NeZero p] in
private theorem inl_square (d : S.DihedralPrimeLifts) :
    S.inl d.square = d.reflection ^ 2 := by
  apply Function.invFun_eq
  rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    map_pow, d.rightHom_reflection, sq, DihedralGroup.sr_mul_self]

private noncomputable def factor (d : S.DihedralPrimeLifts) : DihedralGroup p → DihedralGroup p → N
  | .sr _, .sr _ => d.square
  | _, _ => 1

private theorem mul_section (d : S.DihedralPrimeLifts) (q r : DihedralGroup p) :
    d.toSection q * d.toSection r = S.inl (d.factor q r) * d.toSection (q * r) := by
  rcases q with i | i <;> rcases r with j | j
  · simp only [section_r, factor, map_one, one_mul, DihedralGroup.r_mul_r, rotation_pow_add]
  · simp only [section_r, section_sr, factor, map_one, one_mul, DihedralGroup.r_mul_sr]
    rw [← mul_assoc, d.rotation_mul_reflection, mul_assoc, ← d.rotation_pow_add, neg_add_eq_sub]
  · simp only [section_r, section_sr, factor, map_one, one_mul, DihedralGroup.sr_mul_r,
      d.rotation_pow_add, mul_assoc]
  · simp only [section_r, section_sr, factor, DihedralGroup.sr_mul_sr, inl_square]
    calc
      _ = d.reflection * (d.rotation ^ i.val * d.reflection) * d.rotation ^ j.val := by group
      _ = d.reflection ^ 2 * (d.rotation ^ (-i).val * d.rotation ^ j.val) := by
        rw [d.rotation_mul_reflection, pow_two]; group
      _ = _ := by rw [← d.rotation_pow_add, neg_add_eq_sub]

private theorem factorSet_eq_factor (d : S.DihedralPrimeLifts) (q r : DihedralGroup p) :
    d.toSection.factorSet q r = d.factor q r := by
  change Function.invFun S.inl (d.toSection q * d.toSection r * (d.toSection (q * r))⁻¹) = _
  rw [d.mul_section, mul_inv_cancel_right, Function.leftInverse_invFun S.inl_injective]

/-- The two conjugation actions and the square determine the extension group. -/
theorem mulEquiv_of_same_data (d : S.DihedralPrimeLifts) (d' : S'.DihedralPrimeLifts)
    (hr : S.conjAct d.rotation = S'.conjAct d'.rotation)
    (hs : S.conjAct d.reflection = S'.conjAct d'.reflection) (hc : d.square = d'.square) :
    Nonempty (E ≃* E') := by
  apply Section.mulEquiv_of_same_data d.toSection d'.toSection d.section_one d'.section_one
  · intro q _
    cases q <;> simp only [section_r, section_sr, map_mul, map_pow, hr, hs]
  · intro q r _ _
    rw [d.factorSet_eq_factor, d'.factorSet_eq_factor]
    cases q <;> cases r <;> simp only [factor, hc]

end DihedralPrimeLifts

end GroupExtension
