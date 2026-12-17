module

public import Erdos1160.CentralTwoFreeColumnProjection
public import Erdos1160.OrderOneHundredTwentyEightCertificateChecks

import all Erdos1160.CentralTwoLabeledColumns
import all Erdos1160.OrderOneHundredTwentyEightFastCertificate

/-!
# Free-column projections for checked order-sixty-four root charts

The checked prefix products give the labeled generator words, slot
lookup, and original pivot equations used for a projected linear form.
-/

@[expose] public section

namespace Erdos1160.Order128RootChart

open BinaryEchelon BinaryPivot

/-- The finite group represented by the chart's order-64 root. -/
abbrev RootModel (c : Order128RootChart)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) : FiniteGrp.{0} :=
  centralTwoModel (order64DecodedCocycle c.parentIndex c.parentRoot) hf

/-- The root labels identify group multiplication with the numbered product. -/
theorem labels_mul (c : Order128RootChart)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
    (a b : c.RootModel hf) :
    order64RootLabels c.parentIndex (a * b) =
      order64RootTable c.parentIndex c.parentRoot
        (order64RootLabels c.parentIndex a) (order64RootLabels c.parentIndex b) := by
  let e : c.RootModel hf ≃ Fin 64 := order64RootLabels c.parentIndex
  change e (a * b) = e (centralTwoProduct (order64RootCocycle c.parentIndex c.parentRoot)
    (e.symm (e a)) (e.symm (e b)))
  rw [e.symm_apply_apply, e.symm_apply_apply, order64RootCocycle_eq]
  rfl

/-- The checked prefix products certify the ordinary pivot data. -/
theorem valid_of_checked (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) : c.Valid := by
  let e : c.RootModel hf ≃ Fin 64 := order64RootLabels c.parentIndex
  let m := c.wordMul c.rightProducts
  obtain ⟨hstep, hwords, hslots, hrows, hcols⟩ := hc
  have hfast : m = order64RootTable c.parentIndex c.parentRoot :=
    c.wordMul_eq c.rightProducts hstep hwords hf
  have hm (a b : c.RootModel hf) : e (a * b) = m (e a) (e b) :=
    (c.labels_mul hf a b).trans (congrFun (congrFun hfast.symm _) _)
  have hone : e (1 : c.RootModel hf) = 0 := rfl
  have hunit (a : Fin 64) : m a 0 = a := by
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [← hone, ← hm, mul_one]
  have hassoc (a b t : Fin 64) : m (m a b) t = m a (m b t) := by
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    obtain ⟨z, rfl⟩ := e.surjective t
    rw [← hm, ← hm, ← hm, ← hm, mul_assoc]
  have hprod (a : Fin 64) (i : Fin c.rank) :
      c.rightProducts a i = m a (c.labeledColumns.generator i) := by
    rw [hfast]
    exact hstep a i
  change checkRows (c.labeledColumns.equationRight m c.rightProducts c.equationTriple)
    #[] c.steps = true at hrows
  rw [c.labeledColumns.equationRight_eq m 0 c.rightProducts hprod hassoc hunit, hfast] at hrows
  change c.labeledColumns.ValidSlots m at hslots
  rw [hfast] at hslots
  exact ⟨hwords, hslots, hrows, hcols⟩

/-- Decoding a checked word product agrees with multiplication in the root group. -/
theorem checkedWordMul_decode (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
    (a b : Fin 64) :
    let e : c.RootModel hf ≃ Fin 64 := order64RootLabels c.parentIndex
    e.symm (c.wordMul c.rightProducts a b) = e.symm a * e.symm b := by
  let e : c.RootModel hf ≃ Fin 64 := order64RootLabels c.parentIndex
  change e.symm (c.wordMul c.rightProducts a b) = e.symm a * e.symm b
  apply e.injective
  have hfast := c.wordMul_eq c.rightProducts hc.1 hc.2.1 hf
  rw [e.apply_symm_apply, hfast]
  have hm := c.labels_mul hf (e.symm a) (e.symm b)
  change e (e.symm a * e.symm b) =
    order64RootTable c.parentIndex c.parentRoot (e (e.symm a)) (e (e.symm b)) at hm
  rw [e.apply_symm_apply, e.apply_symm_apply] at hm
  exact hm.symm

/-- Zero labels the identity of the root. -/
theorem root_decode_zero (c : Order128RootChart)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    (order64RootLabels c.parentIndex).symm 0 = (1 : c.RootModel hf) := by
  let e : c.RootModel hf ≃ Fin 64 := order64RootLabels c.parentIndex
  change e.symm 0 = 1
  apply e.injective
  exact e.apply_symm_apply 0

/-- The generator marks and their words in a checked order-64 chart. -/
def checkedGeneratorWords (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    CentralTwoGeneratorWords (c.RootModel hf) (Fin c.rank) :=
  c.labeledColumns.generatorWords (order64RootTable c.parentIndex c.parentRoot) 0
    (order64RootLabels c.parentIndex) (c.labels_mul hf) rfl (c.valid_of_checked hc hf).1

/-- A marked generator is the element with the stored generator label. -/
theorem checkedGeneratorWords_generator (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) (i : Fin c.rank) :
    (c.checkedGeneratorWords hc hf).generator i =
      (order64RootLabels c.parentIndex).symm (c.generator i) := rfl

/-- The group element and marked generator for a stored column slot. -/
def checkedColumnSlots (c : Order128RootChart)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
    (i : Fin c.slotCount) : c.RootModel hf × Fin c.rank :=
  ((order64RootLabels c.parentIndex).symm (c.slot i).1, (c.slot i).2)

private def rootColumnIndex (c : Order128RootChart)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
    (q : c.RootModel hf) (i : Fin c.rank) : Option (Fin c.slotCount) :=
  c.columnIndex (order64RootLabels c.parentIndex q) i

private def rootPivotTriple (c : Order128RootChart)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
    (r : ℕ) : c.RootModel hf × c.RootModel hf × Fin c.rank :=
  let e := order64RootLabels c.parentIndex
  (e.symm (c.equationTriple r).1, e.symm (c.equationTriple r).2.1, (c.equationTriple r).2.2)

private theorem labelled_valid_column_slots {n d m : ℕ} {Q : Type} [Group Q]
    (w : CentralTwoLabeledColumns n d m) (mul : Fin n → Fin n → Fin n) (one : Fin n)
    (e : Q ≃ Fin n) (hm : ∀ a b, e (a * b) = mul (e a) (e b)) (h1 : e 1 = one)
    (hw : w.ValidWords mul one) (hs : w.ValidSlots mul) :
    (w.generatorWords mul one e hm h1 hw).ValidColumnSlots
      (fun q i => w.columnIndex (e q) i) (fun j => (e.symm (w.slot j).1, (w.slot j).2)) := by
  let words := w.generatorWords mul one e hm h1 hw
  intro a i
  have hs' := hs (e a) i
  change match w.columnIndex (e a) i with
    | none => words.word (a * words.generator i) = words.word a ++ [i]
    | some j => (e.symm (w.slot j).1, (w.slot j).2) = (a, i)
  cases h : w.columnIndex (e a) i with
  | none =>
      simpa only [h, words, CentralTwoLabeledColumns.generatorWords, hm,
        e.apply_symm_apply] using hs'
  | some j =>
      have hj : w.slot j = (e a, i) := by simpa only [h] using hs'
      change (e.symm (w.slot j).1, (w.slot j).2) = (a, i)
      rw [hj, e.symm_apply_apply]

private theorem checkedColumnSlots_valid (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    (c.checkedGeneratorWords hc hf).ValidColumnSlots (c.rootColumnIndex hf) (c.checkedColumnSlots hf) :=
  labelled_valid_column_slots (Q := c.RootModel hf) c.labeledColumns
    (order64RootTable c.parentIndex c.parentRoot) 0
    (order64RootLabels c.parentIndex) (c.labels_mul hf) rfl (c.valid_of_checked hc hf).1
    (c.valid_of_checked hc hf).2.1

private theorem checked_cocycle_pivot_rows (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    checkRows ((c.checkedGeneratorWords hc hf).packedEquation
      (c.rootColumnIndex hf) (c.rootPivotTriple hf)) #[] c.steps = true := by
  let e : c.RootModel hf ≃ Fin 64 := order64RootLabels c.parentIndex
  have hp := c.labeledColumns.packed_equation_eq (order64RootTable c.parentIndex c.parentRoot) 0
    e (c.labels_mul hf) rfl (c.valid_of_checked hc hf).1 c.equationTriple
  exact (congrArg (fun eq => checkRows eq #[] c.steps) hp).trans (c.valid_of_checked hc hf).2.2.1

/-- The free coefficients of a factor set on this checked root. -/
def normalizedCocycleFreeAssignment (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
    (f : c.RootModel hf → c.RootModel hf → ZMod 2) : Fin c.free.length → ZMod 2 :=
  (c.checkedGeneratorWords hc hf).freeColumnAssignment (c.checkedColumnSlots hf) c.free f

/-- The free coefficients distinguish all normalized factor sets on a checked root. -/
theorem normalized_cocycle_free_assignment_injective (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    Function.Injective (fun f : {f // IsCentralTwoCocycle f ∧ (c.checkedGeneratorWords hc hf).ColumnsNormalized f} =>
      c.normalizedCocycleFreeAssignment hc hf f.val) :=
  (c.checkedGeneratorWords hc hf).free_column_assignment_injective
    (c.rootColumnIndex hf) (c.checkedColumnSlots hf) (c.checkedColumnSlots_valid hc hf)
    (c.rootPivotTriple hf) c.free c.steps (c.checked_cocycle_pivot_rows hc hf)
    (c.valid_of_checked hc hf).2.2.2

/-- A checked row projection evaluates an additional form on the free coefficients. -/
theorem normalized_cocycle_free_projection (c : Order128RootChart) (hc : c.Checked)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot))
    (f : c.RootModel hf → c.RootModel hf → ZMod 2) (hfc : IsCentralTwoCocycle f)
    (hfn : (c.checkedGeneratorWords hc hf).ColumnsNormalized f)
    (row mask : ℕ) (selected : List ℕ)
    (hprojection : row ^^^ xorWords (selectedPivotRows c.steps selected) = embedFreeMask c.free mask) :
    rowValue ((c.checkedGeneratorWords hc hf).columnValuesAtSlots (c.checkedColumnSlots hf) f) row =
      rowValue (c.normalizedCocycleFreeAssignment hc hf f) mask :=
  (c.checkedGeneratorWords hc hf).normalized_rowValue_eq_free_projection (c.rootColumnIndex hf)
    (c.checkedColumnSlots hf) (c.checkedColumnSlots_valid hc hf) (c.rootPivotTriple hf) c.free c.steps
    (c.checked_cocycle_pivot_rows hc hf) f hfc hfn row mask selected hprojection

end Erdos1160.Order128RootChart

/-- info: 'Erdos1160.Order128RootChart.normalized_cocycle_free_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order128RootChart.normalized_cocycle_free_projection
