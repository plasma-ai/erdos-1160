module

public import Erdos1160.DihedralFixedSquare

import Mathlib.Tactic.Group

/-!
# Extension counts at a fixed rotation action

After the rotation action is specified, the reflection action belongs to
a coset of its centralizer, and the square belongs to its fixed subgroup.
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

/-- The conjugating elements which invert a given element lie in a single
coset of its centralizer when they exist. -/
theorem card_inverters_le_card_centralizer (f : G) :
    Nat.card {g : G // g * f * g⁻¹ = f⁻¹} ≤ Nat.card (Subgroup.centralizer ({f} : Set G)) := by
  classical
  by_cases h : Nonempty {g : G // g * f * g⁻¹ = f⁻¹}
  · let b := Classical.choice h
    let encode (g : {g : G // g * f * g⁻¹ = f⁻¹}) :
        Subgroup.centralizer ({f} : Set G) :=
      ⟨b.val⁻¹ * g.val, Subgroup.mem_centralizer_singleton_iff.mpr (calc
        _ = b.val⁻¹ * (g.val * f * g.val⁻¹) * g.val := by group
        _ = b.val⁻¹ * (b.val * f * b.val⁻¹) * g.val := by rw [g.property, b.property]
        _ = _ := by group)⟩
    refine Nat.card_le_card_of_injective encode fun g₁ g₂ hg => Subtype.ext ?_
    exact mul_left_cancel (congrArg Subtype.val hg)
  · let : IsEmpty {g : G // g * f * g⁻¹ = f⁻¹} := not_nonempty_iff.mp h
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- A fixed rotation action bounds the extension classes by its centralizer
order times its number of fixed points. -/
theorem gWith_dihedralLifts_fixed_rotation_le (N : Type) [Group N] [Finite N] (f : MulAut N) :
    gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3),
      ∃ d : S.DihedralLifts, S.conjAct d.rotation = f) (Nat.card N * 6) ≤
      Nat.card (Subgroup.centralizer ({f} : Set (MulAut N))) *
        Nat.card {x : N // f x = x} := by
  classical
  let P (E : FiniteGrp.{0}) := ∃ S : GroupExtension N E (DihedralGroup 3),
    ∃ d : S.DihedralLifts, S.conjAct d.rotation = f
  let X := classesWith P (Nat.card N * 6)
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, P E ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hP⟩, hE⟩ := x.property
    exact ⟨E, hP, hE⟩
  let E (x : X) := (hrep x).choose
  let S (x : X) : GroupExtension N (E x) (DihedralGroup 3) := (hrep x).choose_spec.1.choose
  let d (x : X) : (S x).DihedralLifts := (hrep x).choose_spec.1.choose_spec.choose
  have hr (x : X) : (S x).conjAct (d x).rotation = f :=
    (hrep x).choose_spec.1.choose_spec.choose_spec
  let J := {g : MulAut N // g * f * g⁻¹ = f⁻¹}
  let F := {x : N // f x = x}
  let code (x : X) : J × F :=
    (⟨(S x).conjAct (d x).reflection, by
      simpa only [map_mul, map_inv, hr x] using congrArg (S x).conjAct (d x).conjugation⟩,
     ⟨(d x).square, (hr x) ▸ (d x).rotation_fixes_square⟩)
  have hinj : Function.Injective code := by
    intro x y hxy
    have he := (d x).mulEquiv_of_same_data (d y) ((hr x).trans (hr y).symm)
      (congrArg (fun v : J × F => v.1.val) hxy) (congrArg (fun v : J × F => v.2.val) hxy)
    apply Subtype.ext
    exact (hrep x).choose_spec.2.symm.trans
      (((cls_eq_iff _ _).2 he).trans (hrep y).choose_spec.2)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (J × F) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card J * Nat.card F := Nat.card_prod _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (card_inverters_le_card_centralizer f)

/-- A nontrivial rotation action on a two-group reduces the fixed-point
factor in the count to one quarter of the kernel order. -/
theorem gWith_dihedralLifts_fixed_rotation_two_pow_le (N : Type) [Group N] [Finite N]
    {a : ℕ} (hN : Nat.card N = 2 ^ a) (f : MulAut N) (hc : f ^ 3 = 1) (hf : f ≠ 1) :
    gWith (fun E => ∃ S : GroupExtension N E (DihedralGroup 3),
      ∃ d : S.DihedralLifts, S.conjAct d.rotation = f) (Nat.card N * 6) ≤
      Nat.card (Subgroup.centralizer ({f} : Set (MulAut N))) * 2 ^ (a - 2) :=
  (gWith_dihedralLifts_fixed_rotation_le N f).trans
    (Nat.mul_le_mul_left _ (card_fixed_by_cube_le_two_pow_sub_two hN f hc hf))

end Erdos1160

/-- info: 'Erdos1160.gWith_dihedralLifts_fixed_rotation_two_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedralLifts_fixed_rotation_two_pow_le
