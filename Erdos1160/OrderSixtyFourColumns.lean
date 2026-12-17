module

public import Erdos1160.CentralTwoColumnCertificate
public import Erdos1160.OrderSixtyFourGeneratorWords

/-!
# Packed generator columns of the order-sixty-four charts

The slot lookup uses seven bits per generator entry. A slot beyond the
end of the list selects a zero entry along the word tree.
-/

@[expose] public section

namespace Erdos1160

/-- The index of a quotient in the list of order-thirty-two models. -/
def order64ParentIndex (i : Fin 90) : Fin 95 := (order64CocycleChart i).parentIndex

/-- The generator rank recorded for a quotient. -/
def order64ChartRank (i : Fin 90) : ℕ := (orderThirtyTwoRankChart (order64ParentIndex i)).rank

/-- The type of packed generator-column positions for a chart. -/
abbrev OrderSixtyFourColumn (i : Fin 90) := Fin (order64CocycleChart i).slots.length

/-- Find a generator-column position from the quotient table entry and generator. -/
def order64TableColumnIndex (i : Fin 90) (a : Fin 32) (g : OrderSixtyFourGenerators i) :
    Option (OrderSixtyFourColumn i) :=
  let k := ((order64CocycleChart i).slotLookup >>> (7 * (order64ChartRank i * a.val + g.val))) % 128
  if h : k < (order64CocycleChart i).slots.length then some ⟨k, h⟩ else none

/-- Find the packed generator-column position, if a slot is present at this pair. -/
def order64ColumnIndex (i : Fin 90) (a : OrderSixtyFourParent i) (g : OrderSixtyFourGenerators i) :
    Option (OrderSixtyFourColumn i) := order64TableColumnIndex i (order64ParentEquiv i a) g

/-- Recover the quotient element and generator of a packed slot. -/
def order64SlotAt (i : Fin 90) (j : OrderSixtyFourColumn i) :
    OrderSixtyFourParent i × OrderSixtyFourGenerators i :=
  let src := (order64CocycleChart i).slots[j.val]'j.isLt
  let : NeZero (order64ChartRank i) := ⟨Nat.ne_of_gt (order64_generator_count_pos i)⟩
  ((order64ParentEquiv i).symm src.1, Fin.ofNat (order64ChartRank i) src.2)

/-- Decode the original generator associativity equation index. -/
def order64EquationTriple (i : Fin 90) (j : ℕ) :
    OrderSixtyFourParent i × OrderSixtyFourParent i × OrderSixtyFourGenerators i :=
  let d := order64ChartRank i
  let : NeZero d := ⟨Nat.ne_of_gt (order64_generator_count_pos i)⟩
  let e := order64ParentEquiv i
  (e.symm (Fin.ofNat 32 (j / d / 32)), e.symm (Fin.ofNat 32 (j / d)), Fin.ofNat d j)

/-- The assignment of all generator columns obtained from the free assignment. -/
def order64ColumnCode (i : Fin 90) (k : ℕ) : ℕ :=
  (BinaryPivot.Data.mk (order64CocycleChart i).basis #[]).code k

/-- The generator entries encoded by a free assignment. -/
def order64DecodedColumns (i : Fin 90) (k : ℕ) :=
  CentralTwoGeneratorWords.decodedColumns (order64ColumnIndex i) (order64ColumnCode i k)

/-- The factor set candidate encoded by a free assignment. -/
def order64DecodedCocycle (i : Fin 90) (k : ℕ) :=
  (order64GeneratorWords i).decodedCocycle (order64ColumnIndex i) (order64ColumnCode i k)

/-- The packed associativity equation used by this chart. -/
def order64PackedEquation (i : Fin 90) (j : ℕ) : ℕ :=
  (order64GeneratorWords i).packedEquation (order64ColumnIndex i) (order64EquationTriple i) j

private theorem column_code_zero (i : Fin 90) : order64ColumnCode i 0 = 0 := by
  unfold order64ColumnCode BinaryPivot.Data.code
  generalize (order64CocycleChart i).basis = basis
  induction basis with
  | nil => rfl
  | cons x basis ih =>
      simp only [List.mapIdx_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢
      exact (Nat.zero_xor _).trans ih

private theorem decoded_columns_zero (i : Fin 90) :
    order64DecodedColumns i 0 = 0 := by
  funext a g
  unfold order64DecodedColumns CentralTwoGeneratorWords.decodedColumns
    CentralTwoGeneratorWords.packedColumns
  rw [column_code_zero, BinaryPivot.PackedRow.evaluate_ofIndex]
  cases order64ColumnIndex i a g <;> simp [BinaryPivot.bit]

/-- The zero free assignment gives the split extension. -/
theorem order64DecodedCocycle_zero (i : Fin 90) : order64DecodedCocycle i 0 = 0 := by
  funext a b
  change (order64GeneratorWords i).columnEval (order64DecodedColumns i 0) a b = 0
  rw [decoded_columns_zero]
  unfold CentralTwoGeneratorWords.columnEval
  generalize (order64GeneratorWords i).word b = path
  generalize (1 : OrderSixtyFourParent i) = start
  induction path generalizing start with
  | nil => rfl
  | cons g path ih =>
      simp only [CentralTwoGeneratorWords.columnWalk, Pi.zero_apply, ih, zero_add]

end Erdos1160
