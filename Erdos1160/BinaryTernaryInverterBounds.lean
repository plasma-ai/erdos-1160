module

public import Erdos1160.BinaryTernaryInvariantPlanes
public import Erdos1160.BinaryTernaryInverterSplit

/-!
# Reflection bounds for binary order-three rotations

Restriction to the moving space is injective when the fixed space has
dimension at most one. The fixed-free bounds distinguish dimensions two
and four.
-/

@[expose] public section

namespace Erdos1160

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Multiplicative automorphisms of a binary vector space are its linear automorphisms. -/
def binaryMulAutLinearEquiv (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :
    MulAut (Multiplicative V) ≃* (V ≃ₗ[ZMod 2] V) where
  toFun a :=
    { AddEquiv.toMultiplicative.symm a with
      map_smul' := ZMod.map_smul (AddEquiv.toMultiplicative.symm a) }
  invFun a := AddEquiv.toMultiplicative a.toAddEquiv
  left_inv _ := MulEquiv.ext fun _ => rfl
  right_inv _ := LinearEquiv.ext fun _ => rfl
  map_mul' _ _ := LinearEquiv.ext fun _ => rfl

/-- The linear realization preserves the number of involutions inverting the rotation. -/
theorem card_binary_mulAut_inverters_eq (a : MulAut (Multiplicative V)) :
    Nat.card {b : MulAut (Multiplicative V) // b ^ 2 = 1 ∧ b * a = a⁻¹ * b} =
      Nat.card (BinaryInverters (binaryMulAutLinearEquiv V a)) := by
  let e := binaryMulAutLinearEquiv V
  apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
  intro b
  change (b ^ 2 = 1 ∧ b * a = a⁻¹ * b) ↔
    (e b ^ 2 = 1 ∧ e b * e a = (e a)⁻¹ * e b)
  simp only [← map_pow, ← map_one e, ← map_inv, ← map_mul, e.injective.eq_iff]

variable [Finite V]

/-- If the moving part has dimension two, there are at most three reflections. -/
theorem card_binary_inverters_le_three_of_moving_finrank
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hfixed : Module.finrank (ZMod 2) (ternaryFixed a) ≤ 1)
    (hmoving : Module.finrank (ZMod 2) (ternaryMoving a) = 2) :
    Nat.card (BinaryInverters a) ≤ 3 := by
  let : Module.Finite (ZMod 2) (ternaryMoving a) := Module.Finite.of_finite
  exact (card_binary_inverters_le_moving a ha hfixed).trans
    (card_binary_inverters_le_three (ternaryMovingRotation_cube a ha)
      (ternaryMovingRotation_free a ha) hmoving)

/-- If the moving part has dimension four, there are at most thirty reflections. -/
theorem card_binary_inverters_le_thirty_of_moving_finrank
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hfixed : Module.finrank (ZMod 2) (ternaryFixed a) ≤ 1)
    (hmoving : Module.finrank (ZMod 2) (ternaryMoving a) = 4) :
    Nat.card (BinaryInverters a) ≤ 30 := by
  let : Module.Finite (ZMod 2) (ternaryMoving a) := Module.Finite.of_finite
  have hcube := ternaryMovingRotation_cube a ha
  have hfree := ternaryMovingRotation_free a ha
  exact (card_binary_inverters_le_moving a ha hfixed).trans
    (card_binary_inverters_le_thirty hcube hfree hmoving
      (five_le_card_invariant_binary_planes (ternaryMovingRotation a ha) hcube hfree hmoving))

end Erdos1160

/-- info: 'Erdos1160.card_binary_inverters_le_three_of_moving_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_inverters_le_three_of_moving_finrank

/-- info: 'Erdos1160.card_binary_inverters_le_thirty_of_moving_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_inverters_le_thirty_of_moving_finrank
