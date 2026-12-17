module

public import Erdos1160.BinaryTernaryInverterSplit

/-!
# Involutive inverters in binary moving dimension six

A fixed-point-free rotation has at most as many involutive inverters as
there are three-dimensional fixed spaces.
-/

@[expose] public section

namespace Erdos1160

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A fixed-point-free binary rotation in dimension six has at most 1395
involutive inverters. -/
theorem card_binary_inverters_le_1395 [Module.Finite (ZMod 2) V]
    {α : V ≃ₗ[ZMod 2] V} (hα : α ^ 3 = 1)
    (hfix : ∀ x : V, α x = x → x = 0) (hV : Module.finrank (ZMod 2) V = 6) :
    Nat.card (BinaryInverters α) ≤ 1395 := by
  classical
  let _ : Finite V := Finite.of_equiv _ (Module.finBasis (ZMod 2) V).equivFun.toEquiv.symm
  let _ : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun F : Submodule (ZMod 2) V => (F : Set V)) SetLike.coe_injective
  calc
    _ ≤ Nat.card {F : Higman.DimSubspace V 3 // F.val.map α.toLinearMap ≠ F.val} :=
      card_binary_inverters_le_moved_subspaces hα hfix (by decide) hV
    _ ≤ Nat.card (Higman.DimSubspace V 3) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = 1395 := by
      rw [Higman.card_dimSubspace_eq_gaussCard, hV, Higman.gaussCard_three_eq (by decide)]
      decide +kernel

/-- If at most one dimension is fixed, six moving dimensions give at most
1395 reflections. -/
theorem card_binary_inverters_le_1395_of_moving_finrank [Finite V]
    (α : V ≃ₗ[ZMod 2] V) (hα : α ^ 3 = 1)
    (hfixed : Module.finrank (ZMod 2) (ternaryFixed α) ≤ 1)
    (hmoving : Module.finrank (ZMod 2) (ternaryMoving α) = 6) :
    Nat.card (BinaryInverters α) ≤ 1395 := by
  let _ : Module.Finite (ZMod 2) (ternaryMoving α) := Module.Finite.of_finite
  exact (card_binary_inverters_le_moving α hα hfixed).trans
    (card_binary_inverters_le_1395 (ternaryMovingRotation_cube α hα)
      (ternaryMovingRotation_free α hα) hmoving)

end Erdos1160

/-- info: 'Erdos1160.card_binary_inverters_le_1395' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_inverters_le_1395

/-- info: 'Erdos1160.card_binary_inverters_le_1395_of_moving_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_inverters_le_1395_of_moving_finrank
