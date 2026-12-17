module

public import Erdos1160.TernarySylowTwoMatrices
public import Erdos1160.WreathTwo
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.IntervalCases

/-!
# A Sylow two subgroup of the ternary general linear group in dimension four

The two equal blocks carry independent copies of a Sylow two subgroup of
the ternary plane. Exchanging the blocks gives the semidirect product
of those two copies by a group of order two.
-/

@[expose] public section

open scoped Matrix MatrixGroups
open Matrix

namespace Erdos1160

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private abbrev T := ZMod 3
private abbrev M := Matrix (Fin 2) (Fin 2) T
private abbrev L := GL (Fin 2) T
private abbrev Block := Fin 2 ⊕ Fin 2

private def wreathBlock (H : Subgroup L) (x : WreathTwo H) : Matrix Block Block T :=
  let a : M := x.left.1.val
  let b : M := x.left.2.val
  if x.right = 1 then fromBlocks a 0 0 b else fromBlocks 0 a b 0

private def wreathBlockHom (H : Subgroup L) : WreathTwo H →* Matrix Block Block T where
  toFun := wreathBlock H
  map_one' := by
    change fromBlocks (1 : M) 0 0 (1 : M) = 1
    exact fromBlocks_one
  map_mul' x y := by
    rcases x with ⟨x, a⟩
    rcases y with ⟨y, b⟩
    rcases wreathTwo_c2_cases a with rfl | rfl <;>
      rcases wreathTwo_c2_cases b with rfl | rfl <;>
      simp [wreathBlock, -SemidirectProduct.mk_eq_inl_mul_inr, wreathTwoSwap_ne_one, fromBlocks_multiply]

private theorem wreathBlock_injective (H : Subgroup L) : Function.Injective (wreathBlock H) := by
  rintro ⟨⟨a, b⟩, x⟩ ⟨⟨c, d⟩, y⟩ h
  rcases wreathTwo_c2_cases x with rfl | rfl <;>
    rcases wreathTwo_c2_cases y with rfl | rfl
  · have h₁ : (a.val : M) = c.val := by
      simpa [wreathBlock] using congrArg toBlocks₁₁ h
    have h₂ : (b.val : M) = d.val := by
      simpa [wreathBlock] using congrArg toBlocks₂₂ h
    exact SemidirectProduct.ext (Prod.ext (Subtype.ext (Units.ext h₁)) (Subtype.ext (Units.ext h₂))) rfl
  · have h₀ : (a.val : M) = 0 := by
      simpa [wreathBlock, wreathTwoSwap_ne_one] using congrArg toBlocks₁₁ h
    exact (Units.ne_zero a.val h₀).elim
  · have h₀ : (c.val : M) = 0 := by
      simpa [wreathBlock, wreathTwoSwap_ne_one] using (congrArg toBlocks₁₁ h).symm
    exact (Units.ne_zero c.val h₀).elim
  · have h₁ : (a.val : M) = c.val := by
      simpa [wreathBlock, wreathTwoSwap_ne_one] using congrArg toBlocks₁₂ h
    have h₂ : (b.val : M) = d.val := by
      simpa [wreathBlock, wreathTwoSwap_ne_one] using congrArg toBlocks₂₁ h
    exact SemidirectProduct.ext (Prod.ext (Subtype.ext (Units.ext h₁)) (Subtype.ext (Units.ext h₂))) rfl

private def reindexBlock : Matrix Block Block T ≃* Matrix (Fin 4) (Fin 4) T :=
  (reindexAlgEquiv T T (finSumFinEquiv : Block ≃ Fin 4)).toMulEquiv

private def wreathGeneralLinearHom (H : Subgroup L) : WreathTwo H →* GL (Fin 4) T :=
  (reindexBlock.toMonoidHom.comp (wreathBlockHom H)).toHomUnits

private theorem wreathGeneralLinearHom_injective (H : Subgroup L) :
    Function.Injective (wreathGeneralLinearHom H) := by
  intro x y h
  exact wreathBlock_injective H (reindexBlock.injective (congrArg Units.val h))

/-- A group isomorphism preserves the number of square roots of the identity. -/
theorem card_square_eq_one_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card {x : G // x ^ 2 = 1} = Nat.card {x : H // x ^ 2 = 1} := by
  apply Nat.card_congr (e.toEquiv.subtypeEquiv ?_)
  intro x
  change x ^ 2 = 1 ↔ e x ^ 2 = 1
  rw [← map_pow, ← map_one (f := e), e.injective.eq_iff]

/-- A Sylow two subgroup in ternary dimension four has order 512
and exactly 52 elements whose square is the identity. -/
theorem exists_sylow_two_ternary_four : ∃ P : Sylow 2 (GL (Fin 4) (ZMod 3)),
    Nat.card P = 512 ∧ Nat.card {p : P // p ^ 2 = 1} = 52 := by
  obtain ⟨H, hH, hs⟩ := exists_sylow_two_ternary_two
  let f := wreathGeneralLinearHom (H : Subgroup L)
  let S := f.range
  let e : WreathTwo H ≃* S := MonoidHom.ofInjective (wreathGeneralLinearHom_injective _)
  have hc : Nat.card S = 512 := by
    rw [← Nat.card_congr e.toEquiv, card_wreathTwo, hH]
    decide
  have hsq : Nat.card {p : S // p ^ 2 = 1} = 52 := calc
    _ = Nat.card {p : WreathTwo H // p ^ 2 = 1} := (card_square_eq_one_congr e).symm
    _ = Nat.card {p : H // p ^ 2 = 1} ^ 2 + Nat.card H := card_square_eq_one_wreathTwo H
    _ = 52 := by rw [hs, hH]; decide
  have hL : Nat.card (GL (Fin 4) (ZMod 3)) = 24261120 :=
    (Matrix.card_GL_field (𝔽 := ZMod 3) 4).trans (by decide +kernel)
  have hindex : S.index = 47385 := by
    have hp := S.card_mul_index
    rw [hc, hL] at hp
    omega
  let hS : IsPGroup 2 S := IsPGroup.of_card (n := 9) hc
  exact ⟨hS.toSylow (by rw [hindex]; decide), hc, hsq⟩

/-- In ternary dimension at most four, a Sylow two subgroup has at most 52
elements whose square is the identity. -/
theorem card_sylow_two_ternary_sq_eq_one_le_of_dim_le_four {d : ℕ} (hd : d ≤ 4)
    (P : Sylow 2 (GL (Fin d) (ZMod 3))) : Nat.card {p : P // p ^ 2 = 1} ≤ 52 := by
  by_cases hsmall : d ≤ 1
  · have hL : Nat.card (GL (Fin d) (ZMod 3)) ≤ 2 := by
      rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card]
      interval_cases d <;> decide +kernel
    calc
      _ ≤ Nat.card P := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ ≤ Nat.card (GL (Fin d) (ZMod 3)) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ ≤ 2 := hL
      _ ≤ _ := by decide
  interval_cases d
  · obtain ⟨Q, _, hQ⟩ := exists_sylow_two_ternary_two
    exact ((card_square_eq_one_congr (P.equiv Q)).trans hQ).le.trans (by decide)
  · obtain ⟨Q, _, hQ⟩ := exists_sylow_two_ternary_three
    exact ((card_square_eq_one_congr (P.equiv Q)).trans hQ).le.trans (by decide)
  · obtain ⟨Q, _, hQ⟩ := exists_sylow_two_ternary_four
    exact ((card_square_eq_one_congr (P.equiv Q)).trans hQ).le

/-- info: 'Erdos1160.exists_sylow_two_ternary_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_sylow_two_ternary_four

/--
info: 'Erdos1160.card_sylow_two_ternary_sq_eq_one_le_of_dim_le_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_sylow_two_ternary_sq_eq_one_le_of_dim_le_four

end Erdos1160
