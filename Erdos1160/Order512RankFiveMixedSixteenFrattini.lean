module

public import Erdos1160.RankFiveMixedSixteenActionCharts
public import Erdos1160.RankFiveMixedSixteenChartCount

/-!
# Rank-five groups with noncentral cyclic eight times cyclic two Frattini subgroup
-/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

/-- Rank-five groups with the specified noncentral Frattini subgroup. -/
def RankFiveMixedSixteenNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty (frattini P ≃* MixedAbelianKernelSixteen) ∧
    ¬ frattini P ≤ center P

/-- The mixed abelian Frattini family has at most forty-one bits of chart data. -/
theorem order512_rank_five_mixed_sixteen_noncentral_frattini_le :
    gWith RankFiveMixedSixteenNoncentralFrattini 512 ≤ 2 ^ 41 := by
  apply rank_five_mixed_sixteen_classes_le_of_chart_cover
  rintro P hP ⟨hr, hK, hn⟩
  exact rank_five_mixed_sixteen_action_chart_cover P hP hr hK hn

end Erdos1160

/-- info: 'Erdos1160.order512_rank_five_mixed_sixteen_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_five_mixed_sixteen_noncentral_frattini_le
