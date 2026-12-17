module

public import Erdos1160.OrderSixtyFourColumnChecks
public import Erdos1160.OrderSixtyFourColumnSlots

/-!
# Completeness of the packed order-sixty-four charts

The lookup distinguishes tree zeros from variables. Checked echelon
certificates then cover the factor set of every normalized extension.
-/

@[expose] public section

namespace Erdos1160

/-- Every normalized cocycle on the selected quotient has a free-assignment code. -/
theorem order64CocycleComplete (i : Fin 90) {c : OrderSixtyFourParent i → OrderSixtyFourParent i → ZMod 2}
    (hc : IsCentralTwoCocycle c) (hz : (order64GeneratorWords i).ColumnsNormalized c) :
    ∃ k : Fin (2 ^ (order64CocycleChart i).basis.length), c = order64DecodedCocycle i k.val :=
  (order64GeneratorWords i).cocycle_complete_of_packed_check (order64ColumnIndex i) (order64SlotAt i)
    (order64_valid_slots i) (order64EquationTriple i) (order64CocycleChart i).basis
    (order64CocycleChart i).steps (order64Checked i) hc hz

end Erdos1160

/-- info: 'Erdos1160.order64CocycleComplete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64CocycleComplete
