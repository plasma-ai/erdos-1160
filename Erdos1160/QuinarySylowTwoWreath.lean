module

public import Erdos1160.TernarySylowTwoWreath

import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# A Sylow two subgroup of the quinary plane

Two independent scalar actions and their exchange give the monomial
Sylow subgroup. Its square-one elements are counted in the wreath product.
-/

@[expose] public section

open scoped Matrix MatrixGroups
open Matrix

namespace Erdos1160

local instance quinarySylowTwoWreathPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance quinarySylowTwoWreathPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private abbrev F := ZMod 5
private abbrev Block := Fin 1 ⊕ Fin 1

private def wreathBlock (x : WreathTwo Fˣ) : Matrix Block Block F :=
  let a := scalar (Fin 1) (x.left.1 : F)
  let b := scalar (Fin 1) (x.left.2 : F)
  if x.right = 1 then fromBlocks a 0 0 b else fromBlocks 0 a b 0

private def wreathBlockHom : WreathTwo Fˣ →* Matrix Block Block F where
  toFun := wreathBlock
  map_one' := by
    change fromBlocks (scalar (Fin 1) (1 : F)) 0 0 (scalar (Fin 1) (1 : F)) = 1
    simp [fromBlocks_one]
  map_mul' x y := by
    rcases x with ⟨x, a⟩
    rcases y with ⟨y, b⟩
    rcases wreathTwo_c2_cases a with rfl | rfl <;>
      rcases wreathTwo_c2_cases b with rfl | rfl <;>
      simp [wreathBlock, -SemidirectProduct.mk_eq_inl_mul_inr, wreathTwoSwap_ne_one,
        -fromBlocks_diagonal, fromBlocks_multiply]

private theorem wreathBlock_injective : Function.Injective wreathBlock := by
  rintro ⟨⟨a, b⟩, x⟩ ⟨⟨c, d⟩, y⟩ h
  rcases wreathTwo_c2_cases x with rfl | rfl <;>
    rcases wreathTwo_c2_cases y with rfl | rfl
  · have h₁ : (a : F) = c := by
      simpa [wreathBlock, scalar_apply] using congrArg (fun M => toBlocks₁₁ M 0 0) h
    have h₂ : (b : F) = d := by
      simpa [wreathBlock, scalar_apply] using congrArg (fun M => toBlocks₂₂ M 0 0) h
    exact SemidirectProduct.ext (Prod.ext (Units.ext h₁) (Units.ext h₂)) rfl
  · have h₀ : (a : F) = 0 := by
      simpa [wreathBlock, scalar_apply, wreathTwoSwap_ne_one] using
        congrArg (fun M => toBlocks₁₁ M 0 0) h
    exact (Units.ne_zero a h₀).elim
  · have h₀ : (c : F) = 0 := by
      simpa [wreathBlock, scalar_apply, wreathTwoSwap_ne_one] using
        (congrArg (fun M => toBlocks₁₁ M 0 0) h).symm
    exact (Units.ne_zero c h₀).elim
  · have h₁ : (a : F) = c := by
      simpa [wreathBlock, scalar_apply, wreathTwoSwap_ne_one] using
        congrArg (fun M => toBlocks₁₂ M 0 0) h
    have h₂ : (b : F) = d := by
      simpa [wreathBlock, scalar_apply, wreathTwoSwap_ne_one] using
        congrArg (fun M => toBlocks₂₁ M 0 0) h
    exact SemidirectProduct.ext (Prod.ext (Units.ext h₁) (Units.ext h₂)) rfl

private def reindexBlock : Matrix Block Block F ≃* Matrix (Fin 2) (Fin 2) F :=
  (reindexAlgEquiv F F (finSumFinEquiv : Block ≃ Fin 2)).toMulEquiv

private def wreathGeneralLinearHom : WreathTwo Fˣ →* GL (Fin 2) F :=
  (reindexBlock.toMonoidHom.comp wreathBlockHom).toHomUnits

private theorem wreathGeneralLinearHom_injective : Function.Injective wreathGeneralLinearHom := by
  intro x y h
  exact wreathBlock_injective (reindexBlock.injective (congrArg Units.val h))

private theorem card_quinary_units : Nat.card Fˣ = 4 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

private theorem card_square_one_quinary_units_le : Nat.card {u : Fˣ // u ^ 2 = 1} ≤ 2 := by
  let code (u : {u : Fˣ // u ^ 2 = 1}) : {x : F // x ^ 2 = 1} :=
    ⟨(u.val : F), congrArg Units.val u.property⟩
  have hcode : Function.Injective code := fun _ _ h =>
    Subtype.ext (Units.ext (congrArg Subtype.val h))
  refine (Nat.card_le_card_of_injective code hcode).trans ?_
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- A Sylow two subgroup of the quinary plane has at most eight elements
whose square is the identity. -/
theorem card_sylow_two_quinary_plane_sq_eq_one_le (P : Sylow 2 (GL (Fin 2) (ZMod 5))) :
    Nat.card {x : P // x ^ 2 = 1} ≤ 8 := by
  let S := wreathGeneralLinearHom.range
  let e : WreathTwo Fˣ ≃* S := MonoidHom.ofInjective wreathGeneralLinearHom_injective
  have hc : Nat.card S = 32 := by
    rw [← Nat.card_congr e.toEquiv, card_wreathTwo, card_quinary_units]
    decide
  have hL : Nat.card (GL (Fin 2) F) = 480 :=
    (Matrix.card_GL_field (𝔽 := F) 2).trans (by decide +kernel)
  have hindex : S.index = 15 := by
    have h := S.card_mul_index
    rw [hc, hL] at h
    omega
  have hS : IsPGroup 2 S := IsPGroup.of_card (n := 5) hc
  let Q : Sylow 2 (GL (Fin 2) F) := hS.toSylow (by rw [hindex]; decide)
  let eP : P ≃* WreathTwo Fˣ := (P.equiv Q).trans e.symm
  calc
    _ = Nat.card {x : WreathTwo Fˣ // x ^ 2 = 1} := card_square_eq_one_congr eP
    _ = Nat.card {x : Fˣ // x ^ 2 = 1} ^ 2 + 4 := by
      rw [card_square_eq_one_wreathTwo, card_quinary_units]
    _ ≤ 8 := Nat.add_le_add_right (Nat.pow_le_pow_left card_square_one_quinary_units_le 2) 4

end Erdos1160

/-- info: 'Erdos1160.card_sylow_two_quinary_plane_sq_eq_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_quinary_plane_sq_eq_one_le
