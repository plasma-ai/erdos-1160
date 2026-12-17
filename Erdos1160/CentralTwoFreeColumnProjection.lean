module

public import Erdos1160.CentralTwoColumnRankCount

import all Erdos1160.BinaryEchelonCertificate
import all Erdos1160.CentralTwoColumnRankCount

/-!
# Additional linear forms on the free cocycle columns

A certified combination of pivot rows may be added to a linear form.
When the result is supported on the free columns, its value depends only
on the recorded free assignment.
-/

@[expose] public section

namespace Erdos1160

open BinaryPivot BinaryEchelon

namespace BinaryEchelon

/-- Transfer a mask on the free coordinates to the full column list. -/
def embedFreeMask {n : ℕ} (free : List (Fin n)) (mask : ℕ) : ℕ :=
  xorWords (List.ofFn fun j : Fin free.length => if mask.testBit j.val then unit free[j.val] else 0)

/-- Read the selected pivot rows, with an out-of-range index contributing zero. -/
def selectedPivotRows {n : ℕ} (steps : List (Step n)) (selected : List ℕ) : List ℕ :=
  selected.map fun j => (steps[j]?.map Step.word).getD 0

/-- An embedded free mask gives the same value when restricted to the free coordinates. -/
theorem rowValue_embedFreeMask {n : ℕ} (x : Fin n → ZMod 2)
    (free : List (Fin n)) (mask : ℕ) :
    rowValue x (embedFreeMask free mask) = rowValue (fun j : Fin free.length => x free[j.val]) mask := by
  rw [embedFreeMask, rowValue_xorWords', List.map_ofFn, List.sum_ofFn, rowValue]
  apply Finset.sum_congr rfl
  intro j _
  change rowValue x (if mask.testBit j.val then unit free[j.val] else 0) =
    if mask.testBit j.val then x free[j.val] else 0
  split <;> simp only [rowValue_zero, rowValue_unit]

/-- A checked pivot reduction preserves a form's value on every solution. -/
theorem rowValue_eq_free_projection_of_checked_pivots {n : ℕ} (x : Fin n → ZMod 2)
    (equation : ℕ → ℕ) (steps : List (Step n)) (free : List (Fin n))
    (hrow : checkRows equation #[] steps = true) (hx : ∀ i, rowValue x (equation i) = 0)
    (row mask : ℕ) (selected : List ℕ)
    (hprojection : row ^^^ xorWords (selectedPivotRows steps selected) = embedFreeMask free mask) :
    rowValue x row = rowValue (fun j : Fin free.length => x free[j.val]) mask := by
  have hpivots := zero_of_checkRows x equation hx #[] (by simp) steps hrow
  have hselected : rowValue x (xorWords (selectedPivotRows steps selected)) = 0 := by
    rw [rowValue_xorWords', selectedPivotRows, List.map_map]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    change rowValue x ((steps[i]?.map Step.word).getD 0) = 0
    cases hi : steps[i]? with
    | none => exact rowValue_zero x
    | some p => exact hpivots p (List.mem_of_getElem? hi)
  have h := congrArg (rowValue x) hprojection
  rwa [rowValue_xor, hselected, add_zero, rowValue_embedFreeMask] at h

end BinaryEchelon

namespace CentralTwoGeneratorWords

variable {Q I : Type} [Group Q]

/-- List the cocycle values at the encoded generator-column slots. -/
def columnValuesAtSlots (w : CentralTwoGeneratorWords Q I) {n : ℕ}
    (slots : Fin n → Q × I) (c : Q → Q → ZMod 2) (j : Fin n) : ZMod 2 :=
  w.columns c (slots j).1 (slots j).2

/-- The coefficients of a normalized cocycle on the recorded free columns. -/
def freeColumnAssignment (w : CentralTwoGeneratorWords Q I) {n : ℕ}
    (slots : Fin n → Q × I) (free : List (Fin n)) (c : Q → Q → ZMod 2)
    (j : Fin free.length) : ZMod 2 :=
  w.columnValuesAtSlots slots c free[j.val]

private theorem packedColumn_eval_at_slots (w : CentralTwoGeneratorWords Q I) {n : ℕ}
    (index : Q → I → Option (Fin n)) (slots : Fin n → Q × I)
    (hs : w.ValidColumnSlots index slots) (c : Q → Q → ZMod 2) (hn : w.ColumnsNormalized c)
    (q : Q) (i : I) :
    PackedRow.evaluate (w.columnValuesAtSlots slots c) (packedColumns index q i) = w.columns c q i := by
  rw [packedColumns, PackedRow.evaluate_ofIndex]
  have h := hs q i
  cases hidx : index q i with
  | none => exact (hn q i (by simpa only [hidx] using h)).symm
  | some j =>
      have he : slots j = (q, i) := by simpa only [hidx] using h
      change w.columns c (slots j).1 (slots j).2 = w.columns c q i
      rw [he]

private theorem rowValue_packedEquation_eq_zero (w : CentralTwoGeneratorWords Q I) {n : ℕ}
    (index : Q → I → Option (Fin n)) (slots : Fin n → Q × I)
    (hs : w.ValidColumnSlots index slots) (triple : ℕ → Q × Q × I)
    (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c) (hn : w.ColumnsNormalized c) (r : ℕ) :
    rowValue (w.columnValuesAtSlots slots c) (w.packedEquation index triple r) = 0 := by
  change PackedRow.evaluate (w.columnValuesAtSlots slots c)
    (w.assocRow (packedColumns index) _ _ _) = 0
  rw [w.map_assocRow]
  simp only [packedColumn_eval_at_slots w index slots hs c hn]
  exact w.assocRow_eq_zero hc hn _ _ _

/-- A normalized cocycle is determined by its assignment on the free columns. -/
theorem free_column_assignment_injective (w : CentralTwoGeneratorWords Q I) {n : ℕ}
    (index : Q → I → Option (Fin n)) (slots : Fin n → Q × I)
    (hs : w.ValidColumnSlots index slots) (triple : ℕ → Q × Q × I)
    (free : List (Fin n)) (steps : List (Step n))
    (hrow : checkRows (w.packedEquation index triple) #[] steps = true)
    (hcol : checkColumns ⟨free.map fun j => (j, 0), #[]⟩ steps = true) :
    Function.Injective (fun c : {c // IsCentralTwoCocycle c ∧ w.ColumnsNormalized c} =>
      w.freeColumnAssignment slots free c.val) := by
  intro c c' h
  have hfree (j : Fin n) (hj : j ∈ free) :
      w.columnValuesAtSlots slots c.val j = w.columnValuesAtSlots slots c'.val j := by
    obtain ⟨k, rfl⟩ := List.get_of_mem hj
    exact congrFun h k
  have heq := funext (free_columns_determine free steps (w.packedEquation index triple) hrow hcol
    (w.columnValuesAtSlots slots c.val) (w.columnValuesAtSlots slots c'.val)
    (rowValue_packedEquation_eq_zero w index slots hs triple c.val c.property.1 c.property.2)
    (rowValue_packedEquation_eq_zero w index slots hs triple c'.val c'.property.1 c'.property.2) hfree)
  apply Subtype.ext
  funext a b
  rw [w.cocycle_eq_columnEval c.property.1 c.property.2,
    w.cocycle_eq_columnEval c'.property.1 c'.property.2]
  congr 1
  funext q i
  rw [← packedColumn_eval_at_slots w index slots hs c.val c.property.2,
    ← packedColumn_eval_at_slots w index slots hs c'.val c'.property.2, heq]

/-- Evaluate a normalized cocycle's additional linear form using only its free columns. -/
theorem normalized_rowValue_eq_free_projection (w : CentralTwoGeneratorWords Q I) {n : ℕ}
    (index : Q → I → Option (Fin n)) (slots : Fin n → Q × I)
    (hs : w.ValidColumnSlots index slots) (triple : ℕ → Q × Q × I)
    (free : List (Fin n)) (steps : List (Step n))
    (hrow : checkRows (w.packedEquation index triple) #[] steps = true)
    (c : Q → Q → ZMod 2) (hc : IsCentralTwoCocycle c) (hn : w.ColumnsNormalized c)
    (row mask : ℕ) (selected : List ℕ)
    (hprojection : row ^^^ xorWords (selectedPivotRows steps selected) = embedFreeMask free mask) :
    rowValue (w.columnValuesAtSlots slots c) row = rowValue (w.freeColumnAssignment slots free c) mask :=
  rowValue_eq_free_projection_of_checked_pivots _ _ _ _ hrow
    (rowValue_packedEquation_eq_zero w index slots hs triple c hc hn) row mask selected hprojection

end CentralTwoGeneratorWords
end Erdos1160

/-- info: 'Erdos1160.CentralTwoGeneratorWords.free_column_assignment_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralTwoGeneratorWords.free_column_assignment_injective

/-- info: 'Erdos1160.CentralTwoGeneratorWords.normalized_rowValue_eq_free_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralTwoGeneratorWords.normalized_rowValue_eq_free_projection
