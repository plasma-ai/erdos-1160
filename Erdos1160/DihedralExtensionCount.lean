module

public import Erdos1160.GroupExtensionKernelCount
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Group

/-!
# Extension counting with the dihedral quotient of order six

When a lift of the rotation has order three and a lift of the reflection inverts it,
the rotation powers give three section values and their translates give the other three.
The only factor correction is the square of the reflection lift. Thus the two conjugation
actions and that square determine the isomorphism class of the extension group.
-/

@[expose] public section

namespace GroupExtension

variable {N E E' : Type*} [Group N] [Group E] [Group E']

/-- A lift of the rotation of order three and a reflection lift which inverts it. -/
structure DihedralLifts (S : GroupExtension N E (DihedralGroup 3)) where
  rotation : E
  reflection : E
  rightHom_rotation : S.rightHom rotation = .r 1
  rightHom_reflection : S.rightHom reflection = .sr 0
  rotation_cube : rotation ^ 3 = 1
  conjugation : reflection * rotation * reflection⁻¹ = rotation⁻¹

namespace DihedralLifts

variable {S : GroupExtension N E (DihedralGroup 3)}
variable {S' : GroupExtension N E' (DihedralGroup 3)}

private theorem rotation_pow_add (d : S.DihedralLifts) (i j : ZMod 3) :
    d.rotation ^ (i + j).val = d.rotation ^ i.val * d.rotation ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ d.rotation_cube).symm

private theorem rotation_pow_neg (d : S.DihedralLifts) (i : ZMod 3) :
    d.rotation ^ (-i).val = (d.rotation ^ i.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← d.rotation_pow_add, neg_add_cancel, ZMod.val_zero, pow_zero]

private theorem pow_mul_reflection (d : S.DihedralLifts) (n : ℕ) :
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

private theorem rotation_mul_reflection (d : S.DihedralLifts) (i : ZMod 3) :
    d.rotation ^ i.val * d.reflection = d.reflection * d.rotation ^ (-i).val := by
  rw [d.rotation_pow_neg, d.pow_mul_reflection]

/-- Use the standard rotation and reflection normal forms as section values. -/
def toSection (d : S.DihedralLifts) : S.Section where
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
theorem section_r (d : S.DihedralLifts) (i : ZMod 3) : d.toSection (.r i) = d.rotation ^ i.val := rfl

@[simp]
theorem section_sr (d : S.DihedralLifts) (i : ZMod 3) :
    d.toSection (.sr i) = d.reflection * d.rotation ^ i.val := rfl

@[simp]
theorem section_one (d : S.DihedralLifts) : d.toSection 1 = 1 := by
  rw [DihedralGroup.one_def, section_r, ZMod.val_zero, pow_zero]

/-- The square of the reflection lift as an element of the kernel. -/
noncomputable def square (d : S.DihedralLifts) : N :=
  Function.invFun S.inl (d.reflection ^ 2)

private theorem inl_square (d : S.DihedralLifts) :
    S.inl d.square = d.reflection ^ 2 := by
  apply Function.invFun_eq
  rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
    map_pow, d.rightHom_reflection, sq, DihedralGroup.sr_mul_self]

private noncomputable def factor (d : S.DihedralLifts) : DihedralGroup 3 → DihedralGroup 3 → N
  | .sr _, .sr _ => d.square
  | _, _ => 1

private theorem mul_section (d : S.DihedralLifts) (q r : DihedralGroup 3) :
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

private theorem factorSet_eq_factor (d : S.DihedralLifts) (q r : DihedralGroup 3) :
    d.toSection.factorSet q r = d.factor q r := by
  change Function.invFun S.inl (d.toSection q * d.toSection r * (d.toSection (q * r))⁻¹) = _
  rw [d.mul_section, mul_inv_cancel_right, Function.leftInverse_invFun S.inl_injective]

/-- The two conjugation actions and the square determine the extension group. -/
theorem mulEquiv_of_same_data (d : S.DihedralLifts) (d' : S'.DihedralLifts)
    (hr : S.conjAct d.rotation = S'.conjAct d'.rotation)
    (hs : S.conjAct d.reflection = S'.conjAct d'.reflection) (hc : d.square = d'.square) :
    Nonempty (E ≃* E') := by
  apply Section.mulEquiv_of_same_data d.toSection d'.toSection d.section_one d'.section_one
  · intro q _
    cases q <;> simp only [section_r, section_sr, map_mul, map_pow, hr, hs]
  · intro q r _ _
    rw [d.factorSet_eq_factor, d'.factorSet_eq_factor]
    cases q <;> cases r <;> simp only [factor, hc]

end DihedralLifts

end GroupExtension

namespace Erdos1160

/-- A fixed kernel yields at most `|Aut N|² * |N|` extensions admitting the indicated lifts. -/
theorem gWith_dihedralLifts_le (N : Type) [Group N] [Finite N] :
    gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3), Nonempty S.DihedralLifts)
      (Nat.card N * 6) ≤ Nat.card (MulAut N) ^ 2 * Nat.card N := by
  classical
  let P (E : FiniteGrp.{0}) := ∃ S : GroupExtension N E (DihedralGroup 3), Nonempty S.DihedralLifts
  let X := classesWith P (Nat.card N * 6)
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension N (E x) (DihedralGroup 3) := (hrep x).choose_spec.1.choose
  let d (x : X) : (S x).DihedralLifts := Classical.choice (hrep x).choose_spec.1.choose_spec
  let code (x : X) : (MulAut N × MulAut N) × N :=
    (((S x).conjAct (d x).rotation, (S x).conjAct (d x).reflection), (d x).square)
  have hinj : Function.Injective code := by
    intro x y hxy
    have he := (d x).mulEquiv_of_same_data (d y)
      (congrArg (fun v : (MulAut N × MulAut N) × N => v.1.1) hxy)
      (congrArg (fun v : (MulAut N × MulAut N) × N => v.1.2) hxy)
      (congrArg Prod.snd hxy)
    apply Subtype.ext
    exact (hrep x).choose_spec.2.symm.trans
      (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ((MulAut N × MulAut N) × N) := Nat.card_le_card_of_injective code hinj
    _ = _ := by rw [Nat.card_prod, Nat.card_prod, sq]

/-- Pool the dihedral extensions that have normalized lifts over all kernel classes. -/
theorem gWith_dihedralLifts_of_kernelOrder_le (k A : ℕ)
    (hA : ∀ N : FiniteGrp.{0}, Nat.card N = k → Nat.card (MulAut N) ≤ A) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = k ∧
      ∃ S : GroupExtension N E (DihedralGroup 3), Nonempty S.DihedralLifts) (k * 6) ≤
      g k * (A ^ 2 * k) := by
  apply gWith_by_kernel_le (fun N E => ∃ S : GroupExtension N E (DihedralGroup 3),
    Nonempty S.DihedralLifts)
  · rintro _ _ _ e ⟨S, ⟨d⟩⟩
    exact ⟨changeKernel e S, ⟨⟨d.rotation, d.reflection, d.rightHom_rotation,
      d.rightHom_reflection, d.rotation_cube, d.conjugation⟩⟩⟩
  · intro N hN
    have hb := gWith_dihedralLifts_le N
    rw [hN] at hb
    exact hb.trans (Nat.mul_le_mul_right k (Nat.pow_le_pow_left (hA N hN) _))

end Erdos1160

/-- info: 'Erdos1160.gWith_dihedralLifts_of_kernelOrder_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedralLifts_of_kernelOrder_le
