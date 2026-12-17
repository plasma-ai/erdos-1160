module

public import Erdos1160.OrderSixtyFourRootFreeProjection

import all Erdos1160.CentralTwoFreeColumnProjection
import all Erdos1160.CentralTwoLabeledColumns
import all Erdos1160.OrderOneHundredTwentyEightFastCertificate
import all Erdos1160.OrderSixtyFourRootFreeProjection

/-!
# Evaluating cocycles from numbered word walks

A projected word walk gives the value of a normalized cocycle at two
numbered group elements. Exclusive-or combines two such evaluations.
-/

@[expose] public section

namespace Erdos1160.Order128RootChart

open BinaryEchelon BinaryPivot

/-- The stored word walk evaluates the cocycle on the two decoded arguments. -/
theorem normalized_cocycle_walk_eval (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
    (f : c.RootModel hf → c.RootModel hf → ZMod 2) (hfc : IsCentralTwoCocycle f)
    (hfn : (c.checkedGeneratorWords hc hf).ColumnsNormalized f) (a b : Fin 64) :
    rowValue ((c.checkedGeneratorWords hc hf).columnValuesAtSlots (c.checkedColumnSlots hf) f)
        (c.labeledColumns.walk (c.wordMul c.rightProducts) a 0 (c.word b)) =
      f ((order64RootLabels c.parentIndex).symm a) ((order64RootLabels c.parentIndex).symm b) := by
  let e : c.RootModel hf ≃ Fin 64 := order64RootLabels c.parentIndex
  let w := c.checkedGeneratorWords hc hf
  let index := c.rootColumnIndex hf
  let values := w.columnValuesAtSlots (c.checkedColumnSlots hf) f
  change rowValue values _ = f (e.symm a) (e.symm b)
  have hwalk := c.labeledColumns.walk_eq (order64RootTable c.parentIndex c.parentRoot)
    e (c.labels_mul hf) (e.symm a) 1 (w.word (e.symm b))
  change (w.columnEval (CentralTwoGeneratorWords.packedColumns index) (e.symm a) (e.symm b)).bits =
    c.labeledColumns.walk (order64RootTable c.parentIndex c.parentRoot)
      (e (e.symm a)) (e 1) (c.word (e (e.symm b))) at hwalk
  rw [e.apply_symm_apply, e.apply_symm_apply, show e 1 = 0 by rfl,
    ← c.wordMul_eq c.rightProducts hc.1 hc.2.1 hf] at hwalk
  rw [← hwalk]
  change PackedRow.evaluate values (w.columnEval (CentralTwoGeneratorWords.packedColumns index)
    (e.symm a) (e.symm b)) = f (e.symm a) (e.symm b)
  rw [w.map_columnEval]
  simp only [values, CentralTwoGeneratorWords.packedColumn_eval_at_slots w index
    (c.checkedColumnSlots hf) (c.checkedColumnSlots_valid hc hf) f hfn]
  exact (w.cocycle_eq_columnEval hfc hfn _ _).symm

/-- The checked projection of a word walk gives its cocycle value on the free coefficients. -/
theorem normalized_cocycle_project_walk (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
    (f : c.RootModel hf → c.RootModel hf → ZMod 2) (hfc : IsCentralTwoCocycle f)
    (hfn : (c.checkedGeneratorWords hc hf).ColumnsNormalized f) (a b : Fin 64)
    (mask : ℕ) (selected : List ℕ)
    (hprojection : c.labeledColumns.walk (c.wordMul c.rightProducts) a 0 (c.word b) ^^^
      xorWords (selectedPivotRows c.steps selected) = embedFreeMask c.free mask) :
    f ((order64RootLabels c.parentIndex).symm a) ((order64RootLabels c.parentIndex).symm b) =
      rowValue (c.normalizedCocycleFreeAssignment hc hf f) mask :=
  (c.normalized_cocycle_walk_eval hc hf f hfc hfn a b).symm.trans
    (c.normalized_cocycle_free_projection hc hf f hfc hfn _ mask selected hprojection)

/-- The checked projection of two word walks gives the sum of their cocycle values. -/
theorem normalized_cocycle_project_walk_xor (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
    (f : c.RootModel hf → c.RootModel hf → ZMod 2) (hfc : IsCentralTwoCocycle f)
    (hfn : (c.checkedGeneratorWords hc hf).ColumnsNormalized f) (a b p q : Fin 64)
    (mask : ℕ) (selected : List ℕ)
    (hprojection : (c.labeledColumns.walk (c.wordMul c.rightProducts) a 0 (c.word b) ^^^
      c.labeledColumns.walk (c.wordMul c.rightProducts) p 0 (c.word q)) ^^^
      xorWords (selectedPivotRows c.steps selected) = embedFreeMask c.free mask) :
    f ((order64RootLabels c.parentIndex).symm a) ((order64RootLabels c.parentIndex).symm b) +
      f ((order64RootLabels c.parentIndex).symm p) ((order64RootLabels c.parentIndex).symm q) =
        rowValue (c.normalizedCocycleFreeAssignment hc hf f) mask := by
  calc
    _ = _ := congrArg₂ (· + ·) (c.normalized_cocycle_walk_eval hc hf f hfc hfn a b).symm
      (c.normalized_cocycle_walk_eval hc hf f hfc hfn p q).symm
    _ = _ := (rowValue_xor _ _ _).symm
    _ = _ := c.normalized_cocycle_free_projection hc hf f hfc hfn _ mask selected hprojection

end Erdos1160.Order128RootChart

/-- info: 'Erdos1160.Order128RootChart.normalized_cocycle_project_walk_xor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order128RootChart.normalized_cocycle_project_walk_xor
