module

public import Erdos1160.PrimeMatrixActionCount

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Involutions in a binary Sylow two subgroup of dimension four

The upper unitriangular matrices have six binary entries. The square
conditions on their entries give twenty-eight elements with square one.
-/

@[expose] public section

open Matrix
open scoped Matrix MatrixGroups Pointwise

namespace Erdos1160

private abbrev UpperFourCode := Fin 6 → ZMod 2
private abbrev FourMatrix := Matrix (Fin 4) (Fin 4) (ZMod 2)
private abbrev FourGL := GL (Fin 4) (ZMod 2)

private def upperFourMatrix (x : UpperFourCode) : FourMatrix :=
  !![1, x 0, x 1, x 2;
     0,   1, x 3, x 4;
     0,   0,   1, x 5;
     0,   0,   0,   1]

private def upperFourMul (x y : UpperFourCode) : UpperFourCode :=
  ![x 0 + y 0,
    x 1 + y 1 + x 0 * y 3,
    x 2 + y 2 + x 0 * y 4 + x 1 * y 5,
    x 3 + y 3,
    x 4 + y 4 + x 3 * y 5,
    x 5 + y 5]

private def upperFourInv (x : UpperFourCode) : UpperFourCode :=
  ![x 0,
    x 1 + x 0 * x 3,
    x 2 + x 0 * x 4 + x 1 * x 5 + x 0 * x 3 * x 5,
    x 3,
    x 4 + x 3 * x 5,
    x 5]

private theorem upperFourMatrix_zero : upperFourMatrix 0 = 1 := by decide +kernel

private theorem upperFourMatrix_mul (x y : UpperFourCode) :
    upperFourMatrix (upperFourMul x y) = upperFourMatrix x * upperFourMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperFourMatrix, upperFourMul, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem upperFourMatrix_injective : Function.Injective upperFourMatrix := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg (fun A : FourMatrix => A 0 1) h
  · exact congrArg (fun A : FourMatrix => A 0 2) h
  · exact congrArg (fun A : FourMatrix => A 0 3) h
  · exact congrArg (fun A : FourMatrix => A 1 2) h
  · exact congrArg (fun A : FourMatrix => A 1 3) h
  · exact congrArg (fun A : FourMatrix => A 2 3) h

private theorem upperFour_inverse_right : ∀ x : UpperFourCode, upperFourMul x (upperFourInv x) = 0 := by
  decide +kernel

private theorem upperFour_inverse_left : ∀ x : UpperFourCode, upperFourMul (upperFourInv x) x = 0 := by
  decide +kernel

private def upperFourUnit (x : UpperFourCode) : FourGL :=
  ⟨upperFourMatrix x, upperFourMatrix (upperFourInv x),
    (upperFourMatrix_mul _ _).symm.trans ((congrArg upperFourMatrix (upperFour_inverse_right x)).trans
      upperFourMatrix_zero),
    (upperFourMatrix_mul _ _).symm.trans ((congrArg upperFourMatrix (upperFour_inverse_left x)).trans
      upperFourMatrix_zero)⟩

private theorem upperFourUnit_mul (x y : UpperFourCode) :
    upperFourUnit x * upperFourUnit y = upperFourUnit (upperFourMul x y) :=
  Units.ext (upperFourMatrix_mul x y).symm

private theorem upperFourUnit_one : upperFourUnit 0 = 1 := Units.ext upperFourMatrix_zero

private theorem upperFourUnit_inv (x : UpperFourCode) :
    (upperFourUnit x)⁻¹ = upperFourUnit (upperFourInv x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [upperFourUnit_mul, upperFour_inverse_right, upperFourUnit_one]

private def upperFourSubgroup : Subgroup FourGL where
  carrier := Set.range upperFourUnit
  one_mem' := ⟨0, upperFourUnit_one⟩
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨upperFourMul x y, (upperFourUnit_mul x y).symm⟩
  inv_mem' := by
    rintro _ ⟨x, rfl⟩
    exact ⟨upperFourInv x, (upperFourUnit_inv x).symm⟩

private noncomputable def upperFourEquiv : UpperFourCode ≃ upperFourSubgroup :=
  Equiv.ofBijective (fun x => ⟨upperFourUnit x, x, rfl⟩)
    ⟨fun _ _ h => upperFourMatrix_injective (congrArg (fun u : upperFourSubgroup => (u.val : FourMatrix)) h),
      fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

private theorem card_upperFourSubgroup : Nat.card upperFourSubgroup = 64 := by
  rw [← Nat.card_congr upperFourEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

private theorem card_upperFourSubgroup_squares : Nat.card {x : upperFourSubgroup // x ^ 2 = 1} ≤ 28 := by
  have he (x : UpperFourCode) : upperFourMul x x = 0 ↔ (upperFourEquiv x) ^ 2 = 1 := by
    rw [pow_two]
    constructor
    · intro h
      apply Subtype.ext
      change upperFourUnit x * upperFourUnit x = 1
      rw [upperFourUnit_mul, h, upperFourUnit_one]
    · intro h
      apply upperFourMatrix_injective
      have hm := congrArg (fun u : upperFourSubgroup => (u.val : FourMatrix)) h
      change upperFourMatrix x * upperFourMatrix x = 1 at hm
      rw [upperFourMatrix_mul, upperFourMatrix_zero, hm]
  rw [← Nat.card_congr (upperFourEquiv.subtypeEquiv he), Nat.card_eq_fintype_card]
  decide +kernel

private theorem exists_binary_four_sylow_two_squares :
    ∃ S : Sylow 2 FourGL, Nat.card {x : S // x ^ 2 = 1} ≤ 28 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 upperFourSubgroup := IsPGroup.of_card (n := 6) card_upperFourSubgroup
  have hGL : Nat.card FourGL = 20160 := by
    rw [Matrix.card_GL_field (𝔽 := ZMod 2), ZMod.card]
    decide +kernel
  have hindex : upperFourSubgroup.index = 315 := by
    have h := upperFourSubgroup.card_mul_index
    rw [card_upperFourSubgroup, hGL] at h
    omega
  exact ⟨hp.toSylow (by rw [hindex]; decide), card_upperFourSubgroup_squares⟩

/-- A two subgroup of the binary four-dimensional automorphism group
has at most twenty-eight elements whose square is one. -/
theorem card_binary_four_aut_pgroup_squares_le
    (U : Subgroup (MulAut (Multiplicative (Fin 4 → ZMod 2)))) (hU : IsPGroup 2 U) :
    Nat.card {x : U // x ^ 2 = 1} ≤ 28 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e := primeCoordinateMulAutEquivGL 2 4
  obtain ⟨T, hT⟩ := exists_binary_four_sylow_two_squares
  let V := U.map e.toMonoidHom
  have hV : IsPGroup 2 V := hU.map e.toMonoidHom
  obtain ⟨S, hS⟩ := hV.exists_le_sylow
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq FourGL S T
  let f : U →* S := (Subgroup.inclusion hS).comp (U.equivMapOfInjective e.toMonoidHom e.injective).toMonoidHom
  have hf : Function.Injective f :=
    (Subgroup.inclusion_injective hS).comp (U.equivMapOfInjective e.toMonoidHom e.injective).injective
  let q : S →* T :=
    ((MulAut.conj a).toMonoidHom.comp S.toSubgroup.subtype).codRestrict T fun x => by
      rw [← ha]
      change MulAut.conj a (x : FourGL) ∈ ((a • S : Sylow 2 FourGL) : Set FourGL)
      rw [Sylow.coe_smul]
      exact Set.smul_mem_smul_set x.property
  have hq : Function.Injective q := fun _ _ h =>
    Subtype.ext ((MulAut.conj a).injective (congrArg Subtype.val h))
  let encode (x : {x : U // x ^ 2 = 1}) : {t : T // t ^ 2 = 1} :=
    ⟨q (f x.val), by rw [← map_pow, ← map_pow, x.property, map_one, map_one]⟩
  exact (Nat.card_le_card_of_injective encode (fun _ _ h =>
    Subtype.ext (hf (hq (congrArg Subtype.val h))))).trans hT

end Erdos1160

/--
info: 'Erdos1160.card_binary_four_aut_pgroup_squares_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_four_aut_pgroup_squares_le
