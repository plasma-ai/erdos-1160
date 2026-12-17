module

public import Erdos1160.TernarySylowTwoBlocks
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open scoped Matrix MatrixGroups
open Matrix

namespace Erdos1160

local instance ternarySylowTwoMatricesPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance ternarySylowTwoMatricesPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

private abbrev T := ZMod 3
private abbrev M := Matrix (Fin 2) (Fin 2) T
private abbrev L := GL (Fin 2) T
private abbrev Code := Fin 8 × Bool

private abbrev Entries := T × T × T × T

private def entriesMatrix (x : Entries) : M := !![x.1, x.2.1; x.2.2.1, x.2.2.2]

private def entriesOne : Entries := (1, 0, 0, 1)

private def entriesMul (x y : Entries) : Entries :=
  (x.1 * y.1 + x.2.1 * y.2.2.1, x.1 * y.2.1 + x.2.1 * y.2.2.2,
    x.2.2.1 * y.1 + x.2.2.2 * y.2.2.1, x.2.2.1 * y.2.1 + x.2.2.2 * y.2.2.2)

private theorem entriesMatrix_injective : Function.Injective entriesMatrix := by
  intro x y h
  exact Prod.ext (congrArg (fun X : M => X 0 0) h)
    (Prod.ext (congrArg (fun X : M => X 0 1) h)
      (Prod.ext (congrArg (fun X : M => X 1 0) h) (congrArg (fun X : M => X 1 1) h)))

private theorem entriesMatrix_one : entriesMatrix entriesOne = 1 := by
  decide +kernel

private theorem entriesMatrix_mul (x y : Entries) :
    entriesMatrix (entriesMul x y) = entriesMatrix x * entriesMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [entriesMatrix, entriesMul, Matrix.mul_apply, Fin.sum_univ_two]

/-- The eight powers of the matrix with first row `(1, -1)` and second row `(1, 1)`. -/
private def cyclicEntries (i : Fin 8) : Entries :=
  ![(1, 0, 0, 1), (1, -1, 1, 1), (0, 1, -1, 0), (1, 1, -1, 1),
    (-1, 0, 0, -1), (-1, 1, -1, -1), (0, -1, 1, 0), (-1, -1, 1, -1)] i

private def codeEntries (p : Code) : Entries :=
  let x := cyclicEntries p.1
  if p.2 then (x.1, -x.2.1, x.2.2.1, -x.2.2.2) else x

private def codeMatrix (p : Code) : M := entriesMatrix (codeEntries p)

private def codeMul (p q : Code) : Code :=
  (Fin.ofNat 8 (p.1.val + (if p.2 then 3 else 1) * q.1.val), xor p.2 q.2)

private def codeInv (p : Code) : Code :=
  (Fin.ofNat 8 (7 * (if p.2 then 3 else 1) * p.1.val), p.2)

set_option maxRecDepth 10000 in
private theorem codeEntries_inv : ∀ p, entriesMul (codeEntries p) (codeEntries (codeInv p)) = entriesOne := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem codeEntries_mul : ∀ p q,
    entriesMul (codeEntries p) (codeEntries q) = codeEntries (codeMul p q) := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem codeEntries_injective : ∀ p q, codeEntries p = codeEntries q → p = q := by
  decide +kernel

private theorem codeMatrix_inv (p : Code) : codeMatrix p * codeMatrix (codeInv p) = 1 := by
  change entriesMatrix _ * entriesMatrix _ = _
  rw [← entriesMatrix_mul, codeEntries_inv, entriesMatrix_one]

private theorem codeMatrix_mul (p q : Code) : codeMatrix p * codeMatrix q = codeMatrix (codeMul p q) := by
  change entriesMatrix _ * entriesMatrix _ = entriesMatrix _
  rw [← entriesMatrix_mul, codeEntries_mul]

private theorem codeMatrix_injective (p q : Code) (h : codeMatrix p = codeMatrix q) : p = q :=
  codeEntries_injective p q (entriesMatrix_injective h)

private theorem coe_code_zero : codeMatrix (0, false) = 1 := entriesMatrix_one

set_option maxRecDepth 10000 in
private theorem codeEntries_inv_left : ∀ p, entriesMul (codeEntries (codeInv p)) (codeEntries p) = entriesOne := by
  decide +kernel

private theorem codeMatrix_inv_left (p : Code) : codeMatrix (codeInv p) * codeMatrix p = 1 := by
  change entriesMatrix _ * entriesMatrix _ = _
  rw [← entriesMatrix_mul, codeEntries_inv_left, entriesMatrix_one]

private def codeUnit (p : Code) : L :=
  ⟨codeMatrix p, codeMatrix (codeInv p), codeMatrix_inv p, codeMatrix_inv_left p⟩

private theorem codeUnit_mul (p q : Code) : codeUnit p * codeUnit q = codeUnit (codeMul p q) :=
  Units.ext (codeMatrix_mul p q)

private theorem codeUnit_inv (p : Code) : (codeUnit p)⁻¹ = codeUnit (codeInv p) :=
  inv_eq_of_mul_eq_one_right (Units.ext (codeMatrix_inv p))

private def ternaryTwoSubgroup : Subgroup L where
  carrier := Set.range codeUnit
  one_mem' := ⟨(0, false), Units.ext coe_code_zero⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨codeMul p q, (codeUnit_mul p q).symm⟩
  inv_mem' := by
    rintro _ ⟨p, rfl⟩
    exact ⟨codeInv p, (codeUnit_inv p).symm⟩

private noncomputable def codeEquiv : Code ≃ ternaryTwoSubgroup :=
  Equiv.ofBijective (fun p => ⟨codeUnit p, p, rfl⟩)
    ⟨fun p q h => codeMatrix_injective p q (congrArg (fun x : ternaryTwoSubgroup => (x.val : M)) h),
      fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩

private theorem card_ternaryTwoSubgroup : Nat.card ternaryTwoSubgroup = 16 := by
  rw [← Nat.card_congr codeEquiv, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card]
  decide

private def squaresToOne (p : Code) : Prop := entriesMul (codeEntries p) (codeEntries p) = entriesOne

private instance (p : Code) : Decidable (squaresToOne p) := by
  unfold squaresToOne
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem card_ternaryTwoSquares : Nat.card {p : ternaryTwoSubgroup // p ^ 2 = 1} = 6 := by
  have he (p : Code) : squaresToOne p ↔ (codeEquiv p) ^ 2 = 1 := by
    rw [pow_two]
    constructor
    · intro h
      apply Subtype.ext
      apply Units.ext
      change codeMatrix p * codeMatrix p = 1
      exact ((entriesMatrix_mul _ _).symm.trans (congrArg entriesMatrix h)).trans entriesMatrix_one
    · intro h
      apply entriesMatrix_injective
      calc
        _ = codeMatrix p * codeMatrix p := entriesMatrix_mul _ _
        _ = 1 := congrArg (fun x : ternaryTwoSubgroup => (x.val : M)) h
        _ = _ := entriesMatrix_one.symm
  rw [← Nat.card_congr (codeEquiv.subtypeEquiv he), Nat.card_eq_fintype_card]
  decide +kernel

/-- A Sylow two subgroup of the ternary general linear group in dimension two
has order sixteen and exactly six elements whose square is the identity. -/
theorem exists_sylow_two_ternary_two : ∃ P : Sylow 2 (GL (Fin 2) (ZMod 3)),
    Nat.card P = 16 ∧ Nat.card {p : P // p ^ 2 = 1} = 6 := by
  have hp : IsPGroup 2 ternaryTwoSubgroup := IsPGroup.of_card (n := 4) card_ternaryTwoSubgroup
  have hL : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
    exact (Matrix.card_GL_field (𝔽 := ZMod 3) 2).trans (by decide +kernel)
  have hindex : ternaryTwoSubgroup.index = 3 := by
    have h := ternaryTwoSubgroup.card_mul_index
    rw [card_ternaryTwoSubgroup, hL] at h
    omega
  exact ⟨hp.toSylow (by rw [hindex]; decide), card_ternaryTwoSubgroup, card_ternaryTwoSquares⟩

/-- A Sylow two subgroup of the ternary general linear group in dimension three
has order thirty-two and exactly twelve elements whose square is the identity. -/
theorem exists_sylow_two_ternary_three : ∃ P : Sylow 2 (GL (Fin 3) (ZMod 3)),
    Nat.card P = 32 ∧ Nat.card {p : P // p ^ 2 = 1} = 12 :=
  exists_sylow_two_ternary_three_of_two exists_sylow_two_ternary_two

end Erdos1160

/-- info: 'Erdos1160.exists_sylow_two_ternary_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_sylow_two_ternary_two

/-- info: 'Erdos1160.exists_sylow_two_ternary_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_sylow_two_ternary_three
