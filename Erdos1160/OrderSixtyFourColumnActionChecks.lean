module

public import Erdos1160.OrderSixtyFourColumns
public import Erdos1160.OrderSixtyFourOrbitCertificates
public import Erdos1160.OrderSixtyFourQuotientAutomorphisms

import Mathlib.Tactic.FinCases

/-!
# Checks on the order-sixty-four coefficient actions

An automorphism acts on the free columns by a packed row at each free
slot. Evaluating those rows on the basis checks the stated action matrix.
-/

@[expose] public section

namespace Erdos1160

open BinaryPivot

/-- The indices of the free generator-column entries. -/
abbrev OrderSixtyFourFree (i : Fin 90) := Fin (order64CocycleChart i).basis.length

/-- The generator-column slot for a free coefficient. -/
def order64FreeSlot (i : Fin 90) (j : OrderSixtyFourFree i) :
    OrderSixtyFourParent i × OrderSixtyFourGenerators i :=
  order64SlotAt i ((order64CocycleChart i).basis.get j).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem table_slot_lookup (i : Fin 90) : ∀ j : OrderSixtyFourColumn i,
    let slot := (order64CocycleChart i).slots.get j
    letI : NeZero (order64ChartRank i) := ⟨Nat.ne_of_gt (order64_generator_count_pos i)⟩
    order64TableColumnIndex i slot.1 (Fin.ofNat (order64ChartRank i) slot.2) = some j := by
  fin_cases i <;> decide +kernel

/-- Looking up the generator entry of a valid slot returns that slot. -/
theorem order64SlotColumnIndex (i : Fin 90) (j : OrderSixtyFourColumn i) :
    order64ColumnIndex i (order64SlotAt i j).1 (order64SlotAt i j).2 = some j := by
  simpa only [order64SlotAt, order64ColumnIndex, Equiv.apply_symm_apply, List.get_eq_getElem]
    using table_slot_lookup i j

/-- The quotient automorphism of an orbit generator. -/
def order64ActionAut (i : Fin 90) (g : Fin (order64AutRows i).length) : MulAut (OrderSixtyFourParent i) :=
  order64QuotientAut i g (order64GeneratorWords i).prod_word

/-- The packed equation for the transformed entry at a free slot. -/
def order64PackedActionRow (i : Fin 90) (g : Fin (order64AutRows i).length)
    (j : OrderSixtyFourFree i) : PackedRow :=
  let slot := order64FreeSlot i j
  (order64GeneratorWords i).columnAction (order64ActionAut i g)
    (CentralTwoGeneratorWords.packedColumns (order64ColumnIndex i)) slot.1 slot.2

/-- The claimed image of one free basis coefficient under the generator. -/
def order64ImageColumn (i : Fin 90) (g k : ℕ) : ℕ :=
  ((order64OrbitChart i).images.getD g #[]).getD k 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
/-- Evaluating an action row on a basis vector gives the claimed bit. -/
theorem order64BasisActionCheck (i : Fin 90) (g : Fin (order64AutRows i).length)
    (j k : OrderSixtyFourFree i) :
    BinaryEchelon.bitParity (order64CocycleChart i).slots.length
      (((order64CocycleChart i).basis.get k).2 &&& (order64PackedActionRow i g j).bits) =
        (order64ImageColumn i g.val k.val).testBit j.val := by
  fin_cases i <;> revert g j k <;> decide +kernel

/-- The orbit and cocycle data have the same generator and coefficient counts. -/
theorem order64ActionDimensions (i : Fin 90) :
    (order64AutRows i).length = (order64OrbitChart i).forest.generatorCount ∧
      (order64CocycleChart i).basis.length = (order64OrbitChart i).coefficientCount := by
  fin_cases i <;> decide +kernel

end Erdos1160
