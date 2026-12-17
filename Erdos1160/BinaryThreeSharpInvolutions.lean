module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Involutions in binary dimension three

Counting square-one binary matrices gives a bound on the automorphisms
of any three-dimensional binary vector space.
-/

@[expose] public section

namespace Erdos1160

private theorem card_binary_three_square_one_matrices :
    Nat.card {m : Matrix (Fin 3) (Fin 3) (ZMod 2) // m ^ 2 = 1} = 22 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- There are at most twenty-two square-one linear automorphisms on a
three-dimensional binary vector space. -/
theorem card_binary_involutions_finrank_three_le_22
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (hd : Module.finrank (ZMod 2) V = 3) :
    Nat.card {e : V ≃ₗ[ZMod 2] V // e ^ 2 = 1} ≤ 22 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let b := Module.finBasisOfFinrankEq (ZMod 2) V hd
  let e := LinearMap.toMatrixAlgEquiv b
  let code (u : {e : V ≃ₗ[ZMod 2] V // e ^ 2 = 1}) :
      {m : Matrix (Fin 3) (Fin 3) (ZMod 2) // m ^ 2 = 1} :=
    ⟨e u.val.toLinearMap, by
      have hu : u.val.toLinearMap ^ 2 = 1 := by
        apply LinearMap.ext
        intro x
        change u.val (u.val x) = x
        exact DFunLike.congr_fun u.property x
      rw [← map_pow, hu, map_one]⟩
  have hinj : Function.Injective code := by
    intro u v h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact DFunLike.congr_fun (e.injective (congrArg Subtype.val h)) x
  exact (Nat.card_le_card_of_injective code hinj).trans_eq card_binary_three_square_one_matrices

end Erdos1160

/-- info: 'Erdos1160.card_binary_involutions_finrank_three_le_22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_involutions_finrank_three_le_22
