module

public import Erdos1160.DihedralFixedSquare

/-!
# Joint reflection and square counts at a fixed rotation

The reflection action squares to the inner automorphism given by the
reflection square. Counting the two coordinates together retains this
relation.
-/

@[expose] public section

namespace GroupExtension.DihedralLifts

variable {N E : Type*} [Group N] [Group E]
variable {S : GroupExtension N E (DihedralGroup 3)}

/-- The square of the reflection action is conjugation by the reflection square. -/
theorem reflection_conjAct_sq (d : S.DihedralLifts) :
    (S.conjAct d.reflection) ^ 2 = MulAut.conj d.square := by
  have hsq : S.inl d.square = d.reflection ^ 2 := by
    apply Function.invFun_eq
    rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
      map_pow, d.rightHom_reflection, sq, DihedralGroup.sr_mul_self]
  rw [← map_pow, ← hsq]
  ext x
  apply S.inl_injective
  rw [GroupExtension.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]

end GroupExtension.DihedralLifts

namespace Erdos1160

/-- An admissible predicate on the square and reflection action bounds the
fixed-rotation fiber by the corresponding dependent pairs. -/
theorem gWith_dihedralLifts_fixed_rotation_le_of_joint_predicate
    (N : Type) [Group N] [Finite N] (σ : MulAut N) (A : N → MulAut N → Prop)
    (hA : ∀ (E : FiniteGrp.{0}) (S : GroupExtension N E (DihedralGroup 3))
      (d : S.DihedralLifts), S.conjAct d.rotation = σ → A d.square (S.conjAct d.reflection)) :
    gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3),
      ∃ d : S.DihedralLifts, S.conjAct d.rotation = σ) (Nat.card N * 6) ≤
      Nat.card (Σ x : {x : N // σ x = x},
        {g : MulAut N // g ^ 2 = MulAut.conj x.val ∧ A x.val g}) := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun g : MulAut N => (g : N → N)) DFunLike.coe_injective
  let P (E : FiniteGrp.{0}) := ∃ S : GroupExtension N E (DihedralGroup 3),
    ∃ d : S.DihedralLifts, S.conjAct d.rotation = σ
  let X := classesWith P (Nat.card N * 6)
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension N (E x) (DihedralGroup 3) := (hrep x).choose_spec.1.choose
  let d (x : X) : (S x).DihedralLifts := (hrep x).choose_spec.1.choose_spec.choose
  have hr (x : X) : (S x).conjAct (d x).rotation = σ :=
    (hrep x).choose_spec.1.choose_spec.choose_spec
  let Y := Σ x : {x : N // σ x = x},
    {g : MulAut N // g ^ 2 = MulAut.conj x.val ∧ A x.val g}
  let code (x : X) : Y :=
    ⟨⟨(d x).square, (hr x) ▸ (d x).rotation_fixes_square⟩,
      ⟨(S x).conjAct (d x).reflection, (d x).reflection_conjAct_sq, hA (E x) (S x) (d x) (hr x)⟩⟩
  have hinj : Function.Injective code := by
    intro x y h
    have he := (d x).mulEquiv_of_same_data (d y) ((hr x).trans (hr y).symm)
      (congrArg (fun v : Y => v.2.val) h) (congrArg (fun v : Y => v.1.val) h)
    apply Subtype.ext
    exact (hrep x).choose_spec.2.symm.trans
      (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2)
  exact Nat.card_le_card_of_injective code hinj

/-- Sum the reflection counts separately over the rotation-fixed squares. -/
theorem gWith_dihedralLifts_fixed_rotation_le_of_joint_predicate_sum_le
    (N : Type) [Group N] [Finite N] (σ : MulAut N) [Fintype {x : N // σ x = x}]
    (A : N → MulAut N → Prop)
    (hA : ∀ (E : FiniteGrp.{0}) (S : GroupExtension N E (DihedralGroup 3))
      (d : S.DihedralLifts), S.conjAct d.rotation = σ → A d.square (S.conjAct d.reflection)) :
    gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3),
      ∃ d : S.DihedralLifts, S.conjAct d.rotation = σ) (Nat.card N * 6) ≤
      ∑ x : {x : N // σ x = x}, Nat.card {g : MulAut N // g ^ 2 = MulAut.conj x.val ∧ A x.val g} := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun g : MulAut N => (g : N → N)) DFunLike.coe_injective
  exact (gWith_dihedralLifts_fixed_rotation_le_of_joint_predicate N σ A hA).trans_eq Nat.card_sigma

end Erdos1160

/-- info: 'GroupExtension.DihedralLifts.reflection_conjAct_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.reflection_conjAct_sq

/-- info: 'Erdos1160.gWith_dihedralLifts_fixed_rotation_le_of_joint_predicate_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedralLifts_fixed_rotation_le_of_joint_predicate_sum_le
