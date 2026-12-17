module

public import Erdos1160.OrderSixtyFourColumnActionTransport
public import Erdos1160.OrderSixtyFourColumnChecks

/-!
# Checked forward moves for the order-sixty-four extension count
-/

@[expose] public section

namespace Erdos1160

/-- A checked forest move transports any cocycle with the source assignment
into a normalized cocycle with the target assignment. -/
theorem order64CocycleStep (i : Fin 90) (g : ℕ) (hg : g < (order64OrbitChart i).forest.generatorCount)
    (x y : Fin (2 ^ (order64CocycleChart i).basis.length))
    (hxy : (order64OrbitChart i).step g x.val = y.val)
    {c : OrderSixtyFourParent i → OrderSixtyFourParent i → ZMod 2}
    (hc : IsCentralTwoCocycle c) (hz : (order64GeneratorWords i).ColumnsNormalized c)
    (hcode : c = order64DecodedCocycle i x.val) :
    ∃ (c' : OrderSixtyFourParent i → OrderSixtyFourParent i → ZMod 2) (_ : IsCentralTwoCocycle c'),
      (order64GeneratorWords i).ColumnsNormalized c' ∧ c' = order64DecodedCocycle i y.val ∧
        ∃ a u, CentralTwoTransport a c' c u :=
  order64CocycleStepFromChecks i (order64Checked i) g hg x y hxy hc hz hcode

end Erdos1160

/-- info: 'Erdos1160.order64CocycleStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order64CocycleStep
