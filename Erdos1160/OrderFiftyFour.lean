module

public import Erdos1160.OrderFiftyFourSplit
import Erdos1160.OrderFiftyFourAbelianKernel
import Erdos1160.OrderFiftyFourNonabelianKernel

/-!
# An upper bound for the number of groups of order fifty-four

The normal Sylow three subgroup is abelian or nonabelian. The abelian
and nonabelian order-two action counts give the bound.
-/

@[expose] public section

namespace Erdos1160

/-- At most thirty groups of order fifty-four exist up to isomorphism. -/
theorem g_fifty_four_le_thirty : g 54 ≤ 30 := by
  have h := g_fifty_four_le_of_models orderFiftyFourAbelianKernelModel
    orderFiftyFourNonabelianKernelModel
    exists_mulEquiv_orderFiftyFourAbelianKernelModel
    exists_mulEquiv_orderFiftyFourNonabelianKernelModel
  rw [Nat.card_fin] at h
  exact h.trans (Nat.add_le_add_left card_orderFiftyFourNonabelianKey_le 10)

/-- info: 'Erdos1160.g_fifty_four_le_thirty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g_fifty_four_le_thirty

end Erdos1160
