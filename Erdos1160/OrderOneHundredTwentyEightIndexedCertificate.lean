module

public import Erdos1160.BinaryIndexedEchelonCertificate
public import Erdos1160.OrderOneHundredTwentyEightPrefixCertificate

/-!
# Indexed order-128 cocycle checks

The generator checks establish the numbered products once. The subsequent
word and pivot checks use those products and read earlier pivots by index.
-/

@[expose] public section

open Erdos1160.BinaryEchelon

namespace Erdos1160.Order128RootChart

/-- Check the stored words against the right-generator product lookup. -/
def ValidGeneratorWords (c : Order128RootChart) (step : Fin 64 → Fin c.rank → Fin 64) : Prop :=
  c.word 0 = [] ∧ (∀ i, c.word (c.generator i) = [i]) ∧
  ∀ q, q ≠ 0 →
    q = step (c.predecessor q).1 (c.predecessor q).2 ∧
      c.word q = c.word (c.predecessor q).1 ++ [(c.predecessor q).2]

instance (c : Order128RootChart) (step : Fin 64 → Fin c.rank → Fin 64) :
    Decidable (c.ValidGeneratorWords step) := by
  unfold ValidGeneratorWords
  infer_instance

/-- Validate the pivot certificate using indexed earlier-row references. -/
def ValidWithIndexedRows (c : Order128RootChart) (mul : Fin 64 → Fin 64 → Fin 64)
    (step : Fin 64 → Fin c.rank → Fin 64) : Prop :=
  (∀ a i, step a i = mul a (c.generator i)) ∧
    c.ValidGeneratorWords step ∧ c.labeledColumns.ValidSlots (c.wordMul step) ∧
    checkRowsIndexed (c.labeledColumns.equationRight (c.wordMul step) step c.equationTriple)
      c.step c.stepCount = true ∧
    checkColumns ⟨c.free.map fun j => (j, 0), #[]⟩ c.steps = true

instance (c : Order128RootChart) (mul : Fin 64 → Fin 64 → Fin 64) (step : Fin 64 → Fin c.rank → Fin 64) :
    Decidable (c.ValidWithIndexedRows mul step) := by
  unfold ValidWithIndexedRows
  infer_instance

/-- Indexed earlier-row references validate the original prefix certificate. -/
theorem validWithPrefix_of_indexed_rows (c : Order128RootChart)
    (mul : Fin 64 → Fin 64 → Fin 64) (step : Fin 64 → Fin c.rank → Fin 64)
    (hmul : mul = order64RootTable c.parentIndex c.parentRoot) (hc : c.ValidWithIndexedRows mul step) :
    c.ValidWithPrefixProducts step := by
  rw [hmul] at hc
  obtain ⟨hstep, hw, hs, hr, hcols⟩ := hc
  have hwords : c.labeledColumns.ValidWords (order64RootTable c.parentIndex c.parentRoot) 0 := by
    simpa only [ValidGeneratorWords, CentralTwoLabeledColumns.ValidWords, labeledColumns, hstep] using hw
  have hrows : checkRows (c.labeledColumns.equationRight (c.wordMul step) step c.equationTriple)
      #[] c.steps = true := checkRows_of_indexed hr
  exact ⟨hstep, hwords, hs, hrows, hcols⟩

/-- An indexed certificate gives the same bound on the fixed-quotient extensions. -/
theorem extension_count_le_of_indexed_rows (c : Order128RootChart)
    (mul : Fin 64 → Fin 64 → Fin 64) (step : Fin 64 → Fin c.rank → Fin 64)
    (hmul : mul = order64RootTable c.parentIndex c.parentRoot) (hc : c.ValidWithIndexedRows mul step)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    gWith (ExtensionOfKernelOrder 2 (centralTwoModel (order64DecodedCocycle c.parentIndex c.parentRoot) hf))
      128 ≤ 2 ^ c.freeCount :=
  c.extension_count_le_of_prefix_products step (c.validWithPrefix_of_indexed_rows mul step hmul hc) hf

/-- info: 'Erdos1160.Order128RootChart.extension_count_le_of_indexed_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extension_count_le_of_indexed_rows

end Erdos1160.Order128RootChart
