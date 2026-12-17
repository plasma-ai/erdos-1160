module

public import Erdos1160.EightFourActionTable
import all Erdos1160.EightFourActionTable
import all Erdos1160.EightFourAutomorphisms

import Mathlib.Data.Nat.Bitwise

/-!
# Adjoining a commuting involution to a marked elementary action row
-/

@[expose] public section

open Finset

namespace Erdos1160

private def transitionsValid (r : Row) : Bool :=
  let L := rowList r
  (List.finRange 64).all fun a =>
    if (rowMask r).testBit a.val then true
    else if eightFourIndexMul a a = 0 ∧
        (L.all fun b => decide (eightFourIndexMul a b = eightFourIndexMul b a)) = true then
      decide (rowMask (adjoinIndex r a) = rowMask r ||| multiplyRowMask a L)
    else true

set_option maxRecDepth 131072 in
set_option maxHeartbeats 10000000 in
private theorem transitionsValid_eq : ∀ r, transitionsValid r = true := by
  apply forall_rows_of_blocks
  intro i
  fin_cases i <;> decide +kernel

private theorem adjoinIndex_mask (r : Row) (a : Index) (ha : (rowMask r).testBit a.val = false)
    (ha₂ : eightFourIndexMul a a = 0)
    (hc : ((rowList r).all fun b => decide (eightFourIndexMul a b = eightFourIndexMul b a)) = true) :
    rowMask (adjoinIndex r a) = rowMask r ||| multiplyRowMask a (rowList r) := by
  have h := List.all_eq_true.mp (show
    ((List.finRange 64).all fun a =>
      if (rowMask r).testBit a.val then true
      else if eightFourIndexMul a a = 0 ∧
          ((rowList r).all fun b => decide (eightFourIndexMul a b = eightFourIndexMul b a)) = true then
        decide (rowMask (adjoinIndex r a) = rowMask r ||| multiplyRowMask a (rowList r))
      else true) = true from transitionsValid_eq r) a (List.mem_finRange a)
  simpa [ha, ha₂, hc] using h

private theorem adjoinIndex_indices (r : Row) (a : Index) (ha : a ∉ rowIndices r)
    (ha₂ : eightFourIndexMul a a = 0)
    (hc : ∀ b ∈ rowIndices r, eightFourIndexMul a b = eightFourIndexMul b a) :
    rowIndices (adjoinIndex r a) = rowIndices r ∪ (rowIndices r).image (eightFourIndexMul a) := by
  have hka : (rowMask r).testBit a.val = false := Bool.eq_false_iff.mpr (by
    simpa only [rowIndices, Finset.mem_filter, Finset.mem_univ, true_and] using ha)
  have haa : ((rowList r).all fun b => decide (eightFourIndexMul a b = eightFourIndexMul b a)) = true := by
    rw [List.all_eq_true]
    intro b hb
    exact decide_eq_true (hc b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rowList_mem r b).mp hb⟩))
  ext i
  rw [Finset.mem_union, Finset.mem_image]
  simp only [rowIndices, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [adjoinIndex_mask r a hka ha₂ haa, Nat.testBit_or, Bool.or_eq_true, multiplyRowMask_testBit]
  exact or_congr Iff.rfl (exists_congr fun b => and_congr (rowList_mem r b) Iff.rfl)

end Erdos1160
