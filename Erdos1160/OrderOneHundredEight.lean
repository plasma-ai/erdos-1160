module

public import Erdos1160.OrderOneHundredEightNormalBound
public import Erdos1160.OrderOneHundredEightNonnormalCount
public import Erdos1160.TernarySylowTwoMatrices

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- There are at most 519 isomorphism classes of groups of order 108. -/
theorem g_one_hundred_eight_le_519 : g 108 ≤ 519 := by
  rw [g_eq_gWith_add_gWith HasNormalOrderTwentySeven (fun _ _ ⟨e⟩ ⟨N, hN, hcard⟩ =>
    ⟨N.map e.toMonoidHom, hN.map e.toMonoidHom e.surjective,
      (Nat.card_congr (e.subgroupMap N).symm.toEquiv).trans hcard⟩)]
  exact Nat.add_le_add
    (gWith_normal_order_twenty_seven_le_of_matrix_sylow
      exists_sylow_two_ternary_two exists_sylow_two_ternary_three)
    gWith_order_one_hundred_eight_nonnormal_three_le

/-- The order-108 bound in the pointwise estimate for exponent seven. -/
theorem g_one_hundred_eight_le_542 : g 108 ≤ 542 := g_one_hundred_eight_le_519.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_eight_le_542' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_eight_le_542
