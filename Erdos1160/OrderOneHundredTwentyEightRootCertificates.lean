module

public import Erdos1160.CentralTwoLabeledColumns
public import Erdos1160.OrderOneHundredTwentyEightCertificateData
public import Erdos1160.OrderSixtyFourLowRank

/-!
# Checking the order-128 cocycle certificates

Order-64 root labels put the binary central coordinate in the high bit.
The verified order-64 cocycle determines the multiplication used to check
the generator words and pivot rows for the next central extension.
-/

@[expose] public section

namespace Erdos1160

open BinaryEchelon

/-- The table labels of an order-64 root, with the order-32 label in the low bits. -/
def order64RootLabels (i : Fin 90) : (OrderSixtyFourParent i × ZMod 2) ≃ Fin 64 :=
  ((Equiv.prodCongr (order64ParentEquiv i) (ZMod.finEquiv 2).toEquiv.symm).trans
    (Equiv.prodComm (Fin 32) (Fin 2))).trans finProdFinEquiv

/-- Decode a root factor set by reading the indexed generator bits. -/
def order64RootCocycle (i : Fin 90) (k : ℕ) (a b : OrderSixtyFourParent i) : ZMod 2 :=
  let code := order64ColumnCode i k
  (order64GeneratorWords i).columnEval
    (fun q g => ((order64ColumnIndex i q g).map (BinaryPivot.bit code)).getD 0) a b

/-- Direct bit evaluation agrees with the order-64 certificate decoder. -/
theorem order64RootCocycle_eq (i : Fin 90) (k : ℕ) :
    order64RootCocycle i k = order64DecodedCocycle i k := by
  funext a b
  let columns (q : OrderSixtyFourParent i) (g : OrderSixtyFourGenerators i) :=
    ((order64ColumnIndex i q g).map (BinaryPivot.bit (order64ColumnCode i k))).getD 0
  have hcol : columns = order64DecodedColumns i k := by
    funext q g
    rw [order64DecodedColumns, CentralTwoGeneratorWords.decodedColumns,
      CentralTwoGeneratorWords.packedColumns, BinaryPivot.PackedRow.evaluate_ofIndex]
  change (order64GeneratorWords i).columnEval columns a b =
    (order64GeneratorWords i).columnEval (order64DecodedColumns i k) a b
  rw [hcol]

/-- Numbered multiplication computed from an order-64 root cocycle. -/
def order64RootTable (i : Fin 90) (k : ℕ) (a b : Fin 64) : Fin 64 :=
  let e := order64RootLabels i
  e (centralTwoProduct (order64RootCocycle i k) (e.symm a) (e.symm b))

namespace Order128RootChart

/-- The label interface for the supplied generator-column data. -/
def labeledColumns (c : Order128RootChart) : CentralTwoLabeledColumns 64 c.rank c.slotCount :=
  ⟨c.generator, c.word, c.predecessor, c.slot, c.columnIndex⟩

/-- Decode a packed equation index to its two elements and generator. -/
def equationTriple (c : Order128RootChart) (r : ℕ) : Fin 64 × Fin 64 × Fin c.rank :=
  let : NeZero c.rank := ⟨c.rank_pos.ne'⟩
  (Fin.ofNat 64 (r / c.rank / 64), Fin.ofNat 64 (r / c.rank), Fin.ofNat c.rank r)

/-- Check the chart against the multiplication of the specified parent and root. -/
def Valid (c : Order128RootChart) : Prop :=
  let mul := order64RootTable c.parentIndex c.parentRoot
  c.labeledColumns.ValidWords mul 0 ∧ c.labeledColumns.ValidSlots mul ∧
    checkRows (c.labeledColumns.equation mul 0 c.equationTriple) #[] c.steps = true ∧
    checkColumns ⟨c.free.map fun j => (j, 0), #[]⟩ c.steps = true

instance (c : Order128RootChart) : Decidable c.Valid := by
  unfold Valid
  infer_instance

/-- A checked chart bounds the order-128 extensions over its specified root. -/
theorem extension_count_le (c : Order128RootChart) (hc : c.Valid)
    (hf : IsCentralTwoCocycle (order64DecodedCocycle c.parentIndex c.parentRoot)) :
    gWith (ExtensionOfKernelOrder 2 (centralTwoModel (order64DecodedCocycle c.parentIndex c.parentRoot) hf))
      128 ≤ 2 ^ c.freeCount := by
  let Q := centralTwoModel (order64DecodedCocycle c.parentIndex c.parentRoot) hf
  let e : Q ≃ Fin 64 := order64RootLabels c.parentIndex
  have hm (a b : Q) : e (a * b) = order64RootTable c.parentIndex c.parentRoot (e a) (e b) := by
    change e (a * b) = e (centralTwoProduct (order64RootCocycle c.parentIndex c.parentRoot)
      (e.symm (e a)) (e.symm (e b)))
    rw [e.symm_apply_apply, e.symm_apply_apply, order64RootCocycle_eq]
    rfl
  have hone : e 1 = 0 := rfl
  exact (c.labeledColumns.extension_count_le _ 0 e hm hone hc.1 hc.2.1
    c.equationTriple c.free c.steps hc.2.2.1 hc.2.2.2 128).trans_eq
    (congrArg (2 ^ ·) c.free_length)

/-- info: 'Erdos1160.Order128RootChart.extension_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extension_count_le

end Order128RootChart

end Erdos1160
