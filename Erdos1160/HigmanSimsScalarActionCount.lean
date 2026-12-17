module

public import Erdos1160.HigmanBinaryRankBoundedArrays
public import Erdos1160.HigmanGeometricCardinality

import Erdos1160.HigmanGaussianCard
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
meta import Lean.Elab.Tactic.Omega

/-!
# Counting scalar Jacobi actions of prescribed rank
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators
local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Scalar bilinear actions with the specified image dimension in the dual of the second factor. -/
abbrev SimsScalarActionsOfRank (d k a : ℕ) :=
  {Θ : (Fin d → 𝔽₂) →ₗ[𝔽₂] (Fin k → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ // Module.finrank 𝔽₂ Θ.range = a}

/-- Evaluation on both coordinate bases embeds the exact-rank actions in the bounded array alphabet. -/
theorem card_simsScalarActionsOfRank_le (d k a : ℕ) :
    Nat.card (SimsScalarActionsOfRank d k a) ≤ 2 ^ (a * (d + k)) := by
  let x := Pi.basisFun 𝔽₂ (Fin d)
  let y := Pi.basisFun 𝔽₂ (Fin k)
  let T := {A : Fin d → Fin k → 𝔽₂ // HasBinaryArrayRankAtMost a A}
  let enc (f : SimsScalarActionsOfRank d k a) : T :=
    ⟨fun i j => f.val (x i) (y j), hasBinaryArrayRankAtMost_of_pairing a f.val f.property.le x y⟩
  have hinj : Function.Injective enc := by
    intro f g h
    apply Subtype.ext
    apply x.ext
    intro i
    apply y.ext
    intro j
    exact congrArg (fun A : T => A.val i j) h
  exact (Nat.card_le_card_of_injective enc hinj).trans (card_binaryRankBoundedArray_le a d k)

/-- Record the actual image subspace once and the image of each first coordinate in that subspace. -/
theorem card_simsScalarActionsOfRank_le_gaussCard (d k a : ℕ) :
    Nat.card (SimsScalarActionsOfRank d k a) ≤ gaussCard k a * 2 ^ (a * d) := by
  classical
  let V := (Fin k → 𝔽₂) →ₗ[𝔽₂] 𝔽₂
  let S := DimSubspace V a
  let x := Pi.basisFun 𝔽₂ (Fin d)
  let I := (U : S) × (Fin d → U.val)
  let enc (f : SimsScalarActionsOfRank d k a) : I :=
    ⟨⟨f.val.range, f.property⟩, fun i => ⟨f.val (x i), ⟨x i, rfl⟩⟩⟩
  have hinj : Function.Injective enc := by
    intro f g he
    apply Subtype.ext
    apply x.ext
    intro i
    exact congrArg (fun p : I => ((p.2 i).val : V)) he
  let : Finite V := Finite.of_injective (fun f : V => (f : (Fin k → 𝔽₂) → 𝔽₂)) DFunLike.coe_injective
  let : Finite (Submodule 𝔽₂ V) := Finite.of_injective (fun U : Submodule 𝔽₂ V => (U : Set V)) SetLike.coe_injective
  let : Fintype S := Fintype.ofFinite _
  have hd : Module.finrank 𝔽₂ V = k := by
    rw [show Module.finrank 𝔽₂ V = Module.finrank 𝔽₂ (Fin k → 𝔽₂) from Module.finrank_linearMap_self _ _ _,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hcard (U : S) : Nat.card (Fin d → U.val) = 2 ^ (a * d) := by
    rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := 𝔽₂),
      Nat.card_zmod, U.property, pow_mul]
  calc
    _ ≤ Nat.card I := Nat.card_le_card_of_injective enc hinj
    _ = ∑ U : S, Nat.card (Fin d → U.val) := Nat.card_sigma
    _ = _ := by
      rw [Finset.sum_const_nat (fun U _ => hcard U), Finset.card_univ, ← Nat.card_eq_fintype_card,
        card_dimSubspace_eq_gaussCard V a, hd]

/-- The Gaussian alphabet saves a quadratic term in the rank up to a factor of four. -/
theorem card_simsScalarActionsOfRank_le_four_pow (d k a : ℕ) (ha : a ≤ k) :
    Nat.card (SimsScalarActionsOfRank d k a) ≤ 4 * 2 ^ (a * (d + k - a)) := by
  refine (card_simsScalarActionsOfRank_le_gaussCard d k a).trans
    ((Nat.mul_le_mul_right _ (gaussCard_le_four_pow k a)).trans_eq ?_)
  rw [Nat.mul_assoc, ← pow_add, ← Nat.mul_add, show k - a + d = d + k - a by omega]

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.card_simsScalarActionsOfRank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsScalarActionsOfRank_le

/--
info: 'Erdos1160.Higman.card_simsScalarActionsOfRank_le_gaussCard' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsScalarActionsOfRank_le_gaussCard

/--
info: 'Erdos1160.Higman.card_simsScalarActionsOfRank_le_four_pow' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_simsScalarActionsOfRank_le_four_pow
