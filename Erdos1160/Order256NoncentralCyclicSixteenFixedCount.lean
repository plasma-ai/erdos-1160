module

public import Erdos1160.RankSixCyclicRotatingChartCount
public import Erdos1160.Order256CyclicAdaptedLifts
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Noncentral cyclic Frattini kernels with sixteen rotation-fixed elements
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- A rank-six group has cyclic noncentral Frattini subgroup of order four
and admits an order-three rotation fixing sixteen elements. -/
def RankSixNoncentralCyclicSixteenFixed (K : FiniteGrp.{0}) : Prop :=
  Group.rank K = 6 ∧ Nonempty ((frattini K) ≃* Multiplicative (ZMod 4)) ∧
    ¬ frattini K ≤ center K ∧
    ∃ a : MulAut K, orderOf a = 3 ∧ Nat.card {x : K // a x = x} = 16

/-- The adapted chart counts the rank-six order-256 kernel classes. -/
theorem gWith_order256_rank_six_noncentral_cyclic_sixteen_fixed_le :
    gWith RankSixNoncentralCyclicSixteenFixed 256 ≤ 2 ^ 20 := by
  refine (Higman.gWith_le_of_order_cover
    (P := RankSixNoncentralCyclicSixteenFixed) (Q := HasRankSixCyclicRotatingChart) ?_).trans
    (gWith_rank_six_cyclic_rotating_chart_le 256)
  rintro K hK ⟨hr, ⟨u⟩, hn, a, ha, hF⟩
  obtain ⟨S, x, hx, hact, hpassive, h0, h1, h2, h4, hkernel⟩ :=
    exists_order256_sixteen_fixed_cyclic_adapted_lifts K hK hr u hn a ha hF
  exact ⟨S, x, a, elementaryExtensionWord_bijective_of_binary_lifts S x hx,
    hact, hpassive, hkernel, h0, h1, h2, h4⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_order256_rank_six_noncentral_cyclic_sixteen_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order256_rank_six_noncentral_cyclic_sixteen_fixed_le
