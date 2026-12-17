module

public import Erdos1160.TernaryDiagonalCertificate
import all Erdos1160.TernaryKleinActions
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Automorphisms of groups of order nine with cube one

The two matrix columns determine an automorphism of the ternary plane.
Checking the 81 column pairs gives the cube-one bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev PlaneGroup := Multiplicative TernaryPlane

private def CubingColumns (s : TernaryColumns) : Prop :=
  ternaryColumnsComp s (ternaryColumnsComp s s) = ternaryColumnsId

private instance (s : TernaryColumns) : Decidable (CubingColumns s) := by
  unfold CubingColumns
  infer_instance

private theorem card_cubing_columns : Nat.card {s : TernaryColumns // CubingColumns s} = 9 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private def automorphismLinear (a : MulAut PlaneGroup) : TernaryPlane →ₗ[ZMod 3] TernaryPlane :=
  let f : TernaryPlane →+ TernaryPlane := a.toAdditive.toAddMonoidHom
  f.toZModLinearMap 3

private theorem automorphismLinear_injective : Function.Injective automorphismLinear := by
  intro a b h
  apply MulEquiv.ext
  intro v
  exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun h (Multiplicative.toAdd v))

/-- At most nine automorphisms of the ternary plane have cube one. -/
theorem card_cubing_to_one_aut_ternary_plane_le :
    Nat.card {a : MulAut (Multiplicative (ZMod 3 × ZMod 3)) // a ^ 3 = 1} ≤ 9 := by
  let encode (a : {a : MulAut PlaneGroup // a ^ 3 = 1}) :
      {s : TernaryColumns // CubingColumns s} := by
    let f := automorphismLinear a.val
    have hCube : f.comp (f.comp f) = LinearMap.id := by
      apply LinearMap.ext
      intro v
      change Multiplicative.toAdd (a.val (a.val (a.val (Multiplicative.ofAdd v)))) = v
      have h := congrArg (fun b : MulAut PlaneGroup => b (Multiplicative.ofAdd v)) a.property
      simpa only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply,
        toAdd_ofAdd] using
        congrArg Multiplicative.toAdd h
    refine ⟨columns f, ?_⟩
    change ternaryColumnsComp (columns f) (ternaryColumnsComp (columns f) (columns f)) =
      ternaryColumnsId
    rw [← columns_comp, ← columns_comp, hCube]
    rfl
  rw [← card_cubing_columns]
  exact Nat.card_le_card_of_injective encode fun _ _ h =>
    Subtype.ext (automorphismLinear_injective (columns_injective (congrArg Subtype.val h)))

/-- At most six automorphisms of the cyclic group of order nine have cube one. -/
theorem card_cubing_to_one_aut_cyclic_nine_le :
    Nat.card {a : MulAut (Multiplicative (ZMod 9)) // a ^ 3 = 1} ≤ 6 := by
  have hCard : Nat.card (MulAut (Multiplicative (ZMod 9))) = 6 := by
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  exact (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hCard

end Erdos1160

/-- info: 'Erdos1160.card_cubing_to_one_aut_ternary_plane_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_cubing_to_one_aut_ternary_plane_le

/-- info: 'Erdos1160.card_cubing_to_one_aut_cyclic_nine_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_cubing_to_one_aut_cyclic_nine_le
