module

public import Erdos1160.EightFourAutomorphisms
import all Erdos1160.EightFourAutomorphisms
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.SplitIfs

/-!
# The finite action table for cyclic eight times cyclic four

The elementary image rows and their extension rule are checked in
coordinates using the finite automorphism model.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem forall_rows_of_blocks {p : Row → Prop}
    (h : ∀ i : Fin 17, ∀ j : Fin 25, p (finProdFinEquiv (i, j))) : ∀ r, p r := by
  intro r
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv : Fin 17 × Fin 25 ≃ Row).surjective r
  exact h i j

private def rowRank (r : Row) : ℕ := eightFourImageRanks[r.val]!

/-- The padded marked basis of an elementary action image. -/
def eightFourRowBasis (r : Fin 425) (i : Fin 5) : Fin 64 :=
  Fin.ofNat 64 (eightFourImageBasisCodes[r.val]! >>> (6 * i.val))

private def rowMask (r : Row) : ℕ := eightFourImageMasks[r.val]!

private def rowIndices (r : Row) : Finset Index :=
  Finset.univ.filter fun i => (rowMask r).testBit i.val

private def rowList (r : Row) : List Index :=
  (List.finRange 64).filter fun i => (rowMask r).testBit i.val

private theorem rowList_mem (r : Row) (i : Index) :
    i ∈ rowList r ↔ (rowMask r).testBit i.val = true := by
  simp only [rowList, List.mem_filter, List.mem_finRange, true_and]

private def multiplyRowMask (a : Index) (L : List Index) : ℕ :=
  L.foldr (fun j m => 2 ^ (eightFourIndexMul a j).val ||| m) 0

private theorem multiplyRowMask_testBit (a : Index) (L : List Index) (i : Index) :
    (multiplyRowMask a L).testBit i.val = true ↔ ∃ j ∈ L, eightFourIndexMul a j = i := by
  induction L with
  | nil => simp [multiplyRowMask]
  | cons j L ih =>
    change (2 ^ (eightFourIndexMul a j).val ||| multiplyRowMask a L).testBit i.val = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
    constructor
    · rintro (h | h)
      · exact ⟨j, List.mem_cons_self, Fin.ext h⟩
      · obtain ⟨k, hk, hki⟩ := h
        exact ⟨k, List.mem_cons_of_mem _ hk, hki⟩
    · rintro ⟨k, hk, hki⟩
      rcases List.mem_cons.mp hk with rfl | hk
      · exact Or.inl (congrArg Fin.val hki)
      · exact Or.inr ⟨k, hk, hki⟩

private def adjoinIndex (r : Row) (a : Index) : Row :=
  Fin.ofNat 425 ((eightFourImageTransitions[r.val]! >>> (9 * a.val)) &&& 511)

private theorem rowIndices_zero : rowIndices 0 = {0} := by decide +kernel

private theorem rowIndices_mem_zero : ∀ r : Row, 0 ∈ rowIndices r := by
  apply forall_rows_of_blocks
  intro i
  fin_cases i <;> decide +kernel

private abbrev RowDomain (r : Row) :=
  Multiplicative (Fin (rowRank r) → ZMod 2)

private local instance rowFintype (r : Row) : Fintype (RowDomain r) :=
  inferInstanceAs (Fintype (Fin (rowRank r) → ZMod 2))

private local instance rowDecidableEq (r : Row) : DecidableEq (RowDomain r) :=
  inferInstanceAs (DecidableEq (Fin (rowRank r) → ZMod 2))

private def rowValue (r : Row) (v : RowDomain r) : Index :=
  ([0, 1, 2, 3, 4] : List (Fin 5)).foldl (fun a i =>
    if h : i.val < rowRank r then
      if v.toAdd ⟨i.val, h⟩ = 1 then eightFourIndexMul a (eightFourRowBasis r i) else a
    else a) 0

private theorem rowValue_one : ∀ r : Row, rowValue r 1 = 0 := by
  apply forall_rows_of_blocks
  intro i
  fin_cases i <;> decide +kernel

private theorem rowBasis_square :
    ∀ (r : Row) (i : Fin 5), i.val < rowRank r →
      eightFourIndexMul (eightFourRowBasis r i) (eightFourRowBasis r i) = 0 := by
  apply forall_rows_of_blocks
  intro i
  fin_cases i <;> decide +kernel

private theorem rowBasis_commute :
    ∀ (r : Row) (i j : Fin 5), i.val < rowRank r → j.val < rowRank r →
      eightFourIndexMul (eightFourRowBasis r i) (eightFourRowBasis r j) =
      eightFourIndexMul (eightFourRowBasis r j) (eightFourRowBasis r i) := by
  apply forall_rows_of_blocks
  intro i
  fin_cases i <;> decide +kernel

private def rowFactor (r : Row) (v : RowDomain r) (i : Fin 5) : MulAut EightFourKernel :=
  if h : i.val < rowRank r then
    if v.toAdd ⟨i.val, h⟩ = 1 then eightFourAut (eightFourRowBasis r i) else 1
  else 1

private theorem rowFactor_mul (r : Row) (v w : RowDomain r) (i : Fin 5) :
    rowFactor r (v * w) i = rowFactor r v i * rowFactor r w i := by
  by_cases hi : i.val < rowRank r
  · have hsq : eightFourAut (eightFourRowBasis r i) * eightFourAut (eightFourRowBasis r i) = 1 := by
      rw [← eightFourAut_mul, rowBasis_square r i hi, eightFourAut_zero]
    have hbit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide +kernel
    have hadd : (v * w).toAdd ⟨i.val, hi⟩ = v.toAdd ⟨i.val, hi⟩ + w.toAdd ⟨i.val, hi⟩ := rfl
    rcases hbit (v.toAdd ⟨i.val, hi⟩) with hv | hv <;>
      rcases hbit (w.toAdd ⟨i.val, hi⟩) with hw | hw <;>
      simp [rowFactor, hi, hadd, hv, hw, hsq,
        show (1 : ZMod 2) + 1 = 0 by decide]
  · simp [rowFactor, hi]

private theorem rowFactor_commute (r : Row) (v w : RowDomain r) (i j : Fin 5) :
    Commute (rowFactor r v i) (rowFactor r w j) := by
  by_cases hi : i.val < rowRank r
  · by_cases hj : j.val < rowRank r
    · have h : Commute (eightFourAut (eightFourRowBasis r i)) (eightFourAut (eightFourRowBasis r j)) := by
        change eightFourAut (eightFourRowBasis r i) * eightFourAut (eightFourRowBasis r j) = _
        rw [← eightFourAut_mul, ← eightFourAut_mul, rowBasis_commute r i j hi hj]
      simp only [rowFactor, dite_eq_left hi, dite_eq_left hj]
      split_ifs <;> first | exact h | simp
    · simp [rowFactor, hj]
  · simp [rowFactor, hi]

private theorem rowFold_aut_eq_prod (r : Row) (v : RowDomain r) (l : List (Fin 5)) (a : Index) :
    eightFourAut (l.foldl (fun b i =>
      if h : i.val < rowRank r then
        if v.toAdd ⟨i.val, h⟩ = 1 then eightFourIndexMul b (eightFourRowBasis r i) else b
      else b) a) = eightFourAut a * (l.map (rowFactor r v)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    have hstep : eightFourAut (if h : i.val < rowRank r then
        if v.toAdd ⟨i.val, h⟩ = 1 then eightFourIndexMul a (eightFourRowBasis r i) else a
      else a) = eightFourAut a * rowFactor r v i := by
      unfold rowFactor
      split_ifs <;> simp only [eightFourAut_mul, mul_one]
    rw [ih, hstep, mul_assoc]

private theorem rowValue_mul (r : Row) :
    ∀ v w : RowDomain r, rowValue r (v * w) = eightFourIndexMul (rowValue r v) (rowValue r w) := by
  intro v w
  have hprod (l : List (Fin 5)) : (l.map (rowFactor r (v * w))).prod =
      (l.map (rowFactor r v)).prod * (l.map (rowFactor r w)).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hc : Commute (rowFactor r w i) (l.map (rowFactor r v)).prod :=
        Commute.list_prod_right _ _ (by
          intro _ hz
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
          exact rowFactor_commute r w v i j)
      simp only [List.map_cons, List.prod_cons, rowFactor_mul, ih]
      exact hc.mul_mul_mul_comm _ _
  have hvalue (u : RowDomain r) : eightFourAut (rowValue r u) =
      (([0, 1, 2, 3, 4] : List (Fin 5)).map (rowFactor r u)).prod := by
    unfold rowValue
    rw [rowFold_aut_eq_prod, eightFourAut_zero, one_mul]
  apply eightFourAut_injective
  simp only [eightFourAut_mul, hvalue]
  exact hprod _

private theorem rowRank_le_five : ∀ r : Row, rowRank r ≤ 5 := by
  apply forall_rows_of_blocks
  intro i
  fin_cases i <;> decide +kernel

private theorem rowValue_basis : ∀ (r : Row) (i : Fin 5),
    rowValue r (Multiplicative.ofAdd
      (fun k : Fin (rowRank r) => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
        (Fin.castLE (rowRank_le_five r) k))) = eightFourRowBasis r i := by
  apply forall_rows_of_blocks
  intro i
  fin_cases i <;> decide +kernel

end Erdos1160
