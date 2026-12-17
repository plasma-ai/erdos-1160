module

public import Erdos1160.BinaryBasisProjection
public import Erdos1160.OrderSixtyFourColumnSlots
public import Erdos1160.OrderSixtyFourColumnActionChecks

/-!
# Action on order-sixty-four extension coordinates

The action is evaluated on the free-column basis. Additivity gives the
packed step on every assignment. Each realized step transports a cocycle
through the corresponding quotient automorphism.
-/

@[expose] public section

namespace Erdos1160

open BinaryPivot

private def solverData (i : Fin 90) : Data (order64CocycleChart i).slots.length :=
  ⟨(order64CocycleChart i).basis, #[]⟩

private theorem code_bit_at_free (i : Fin 90)
    (h : BinaryEchelon.check (order64CocycleChart i).basis (order64CocycleChart i).steps
      (order64PackedEquation i) = true) (k : ℕ) (hk : k < 2 ^ (order64CocycleChart i).basis.length)
    (j : OrderSixtyFourFree i) : order64DecodedColumns i k (order64FreeSlot i j).1 (order64FreeSlot i j).2 = bit k j := by
  change (BinaryEchelon.checkRows (order64PackedEquation i) #[] (order64CocycleChart i).steps &&
    BinaryEchelon.checkColumns (solverData i) (order64CocycleChart i).steps &&
    BinaryEchelon.checkBasis (solverData i) (order64CocycleChart i).steps) = true at h
  have hB : BinaryEchelon.checkBasis (solverData i) (order64CocycleChart i).steps = true :=
    (Bool.and_eq_true_iff.mp h).2
  simp only [BinaryEchelon.checkBasis, Bool.and_eq_true, decide_eq_true_eq] at hB
  have hd (p : Fin (order64CocycleChart i).slots.length × ℕ) (hp : p ∈ (solverData i).basis)
      (a : Fin (order64CocycleChart i).slots.length) (ha : a ∈ (solverData i).freeColumns) :
      bit p.2 a = if p.1 = a then 1 else 0 := by
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hB.2 p hp)).1
    have he := beq_iff_eq.mp (List.all_eq_true.mp h a ha)
    simp [bit, he]
  unfold order64DecodedColumns CentralTwoGeneratorWords.decodedColumns CentralTwoGeneratorWords.packedColumns
  rw [PackedRow.evaluate_ofIndex]
  change (((order64ColumnIndex i (order64FreeSlot i j).1 (order64FreeSlot i j).2).map
    (bit (order64ColumnCode i k))).getD 0) = bit k j
  rw [order64FreeSlot, order64SlotColumnIndex]
  exact (solverData i).code_bit_at_basis hB.1 hd j k hk

open scoped BigOperators

private theorem rowValue_bit_xor {n : ℕ} (x y r : ℕ) :
    rowValue (bit (n := n) (x ^^^ y)) r = rowValue (bit (n := n) x) r + rowValue (bit (n := n) y) r := by
  simp only [rowValue, bit_xor, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

private theorem row_eq_step_bit (i : Fin 90) (g : Fin (order64AutRows i).length)
    (j : OrderSixtyFourFree i) (x : ℕ) (hx : x < 2 ^ (order64CocycleChart i).basis.length) :
    rowValue (bit (n := (order64CocycleChart i).slots.length) (order64ColumnCode i x))
      (order64PackedActionRow i g j).bits = bit ((order64OrbitChart i).step g.val x) j := by
  let r := (order64PackedActionRow i g j).bits
  let d := (order64CocycleChart i).basis.length
  let T (x : ℕ) := binaryAssignment d (order64ImageColumn i g.val) x
  have hT (x : ℕ) : (order64OrbitChart i).step g.val x = T x := by
    unfold OrderSixtyFourOrbitChart.step T d order64ImageColumn
    rw [(order64ActionDimensions i).2]
  rw [hT]
  change rowValue (bit (n := (order64CocycleChart i).slots.length) ((solverData i).code x)) r = bit (T x) j
  refine binaryAssignment_induction (P := fun a => rowValue
    (bit (n := (order64CocycleChart i).slots.length) ((solverData i).code a)) r = bit (T a) j) d ?_ ?_ ?_ x hx
  · simp [T, rowValue, bit]
  · intro a b ha hb
    rw [Data.code_xor, rowValue_bit_xor, ha, hb]
    unfold T
    rw [binaryAssignment_xor, bit_xor]
  · intro k hk
    let q : OrderSixtyFourFree i := ⟨k, hk⟩
    change rowValue (bit (n := (order64CocycleChart i).slots.length) ((solverData i).code (2 ^ q.val))) r =
      bit (binaryAssignment d (order64ImageColumn i g.val) (2 ^ q.val)) j
    rw [(solverData i).code_two_pow q, binaryAssignment_two_pow _ _ q.isLt, BinaryEchelon.rowValue_bit]
    change (if BinaryEchelon.bitParity (order64CocycleChart i).slots.length
        (((order64CocycleChart i).basis.get q).2 &&& r) then 1 else 0) = bit (order64ImageColumn i g.val q.val) j
    rw [order64BasisActionCheck i g j q]
    rfl

private theorem columnAction_eq_step_bit (i : Fin 90) (g : Fin (order64AutRows i).length)
    (j : OrderSixtyFourFree i) (x : ℕ) (hx : x < 2 ^ (order64CocycleChart i).basis.length) :
    (order64GeneratorWords i).columnAction (order64ActionAut i g) (order64DecodedColumns i x)
      (order64FreeSlot i j).1 (order64FreeSlot i j).2 = bit ((order64OrbitChart i).step g.val x) j := by
  rw [← row_eq_step_bit i g j x hx]
  change _ = PackedRow.evaluate (bit (order64ColumnCode i x))
    ((order64GeneratorWords i).columnAction (order64ActionAut i g)
      (CentralTwoGeneratorWords.packedColumns (order64ColumnIndex i)) (order64FreeSlot i j).1 (order64FreeSlot i j).2)
  rw [(order64GeneratorWords i).map_columnAction]
  rfl

private theorem columns_of_decoded (i : Fin 90) (x : ℕ) :
    (order64GeneratorWords i).columns (order64DecodedCocycle i x) = order64DecodedColumns i x := by
  funext a g
  exact (order64GeneratorWords i).columnEval_generator (order64DecodedColumns i x) a g

private theorem nat_eq_of_free_bits {d x y : ℕ} (hx : x < 2 ^ d) (hy : y < 2 ^ d)
    (h : ∀ j : Fin d, bit x j = bit y j) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < d
  · obtain hb := h ⟨j, hj⟩
    cases hx : x.testBit j <;> cases hy : y.testBit j <;> simp [bit, hx, hy] at hb ⊢
  · have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt hj)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hp), Nat.testBit_lt_two_pow (hy.trans_le hp)]

/-- A checked forest move transports any cocycle with the source assignment
into a normalized cocycle with the target assignment. -/
theorem order64CocycleStepFromChecks (i : Fin 90)
    (hcheck : BinaryEchelon.check (order64CocycleChart i).basis (order64CocycleChart i).steps
      (order64PackedEquation i) = true) (g : ℕ) (hg : g < (order64OrbitChart i).forest.generatorCount)
    (x y : Fin (2 ^ (order64CocycleChart i).basis.length))
    (hxy : (order64OrbitChart i).step g x.val = y.val)
    {c : OrderSixtyFourParent i → OrderSixtyFourParent i → ZMod 2}
    (hc : IsCentralTwoCocycle c) (hz : (order64GeneratorWords i).ColumnsNormalized c)
    (hcode : c = order64DecodedCocycle i x.val) :
    ∃ (c' : OrderSixtyFourParent i → OrderSixtyFourParent i → ZMod 2) (_ : IsCentralTwoCocycle c'),
      (order64GeneratorWords i).ColumnsNormalized c' ∧ c' = order64DecodedCocycle i y.val ∧
        ∃ a u, CentralTwoTransport a c' c u := by
  let g' : Fin (order64AutRows i).length := ⟨g, (order64ActionDimensions i).1.symm ▸ hg⟩
  obtain ⟨c', hc', hz', hcols, u, hu⟩ := (order64GeneratorWords i).exists_columnAction (order64ActionAut i g') hc hz
  obtain ⟨k, hk⟩ := (order64GeneratorWords i).cocycle_complete_of_packed_check
    (order64ColumnIndex i) (order64SlotAt i) (order64_valid_slots i) (order64EquationTriple i)
    (order64CocycleChart i).basis (order64CocycleChart i).steps hcheck hc' hz'
  change c' = order64DecodedCocycle i k.val at hk
  have hbits (j : OrderSixtyFourFree i) : bit k.val j = bit y.val j := by
    rw [hcode, columns_of_decoded] at hcols
    have hj := congrFun (congrFun hcols (order64FreeSlot i j).1) (order64FreeSlot i j).2
    rw [hk, columns_of_decoded, code_bit_at_free i hcheck k.val k.isLt,
      columnAction_eq_step_bit i g' j x.val x.isLt] at hj
    exact hj.trans (congrArg (fun t => bit t j) hxy)
  have he := nat_eq_of_free_bits k.isLt y.isLt hbits
  exact ⟨c', hc', hz', hk.trans (congrArg (order64DecodedCocycle i) he), order64ActionAut i g', u, hu⟩

end Erdos1160

/-- info: 'Erdos1160.order64CocycleStepFromChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64CocycleStepFromChecks
