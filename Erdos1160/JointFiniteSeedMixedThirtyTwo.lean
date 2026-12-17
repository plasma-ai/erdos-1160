module

public import Erdos1160.JointFiniteSeed
public import Erdos1160.Order1024RankFiveMixedThirtyTwoFrattini

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

/-!
# The mixed order-32 Frattini contribution to the finite seed

The rank-five count for a noncentral cyclic sixteen times cyclic two
Frattini subgroup reduces the order-1024 allowance in the exponent-twelve proof.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The rank-four and rank-five classes remaining after the mixed Frattini count. -/
def Order1024RankFourFiveMixedThirtyTwoResidual (P : FiniteGrp.{0}) : Prop :=
  Order1024RankFourFiveResidual P ∧ ¬ RankFiveMixedThirtyTwoNoncentralFrattini P

/-- Add the verified mixed Frattini family to the remaining rank-four
and rank-five classes at order 1024. -/
theorem order1024_rank_four_five_residual_le_of_mixed_thirty_two
    (h1024 : gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502) :
    gWith Order1024RankFourFiveResidual 1024 ≤ 18591709788034998 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![RankFiveMixedThirtyTwoNoncentralFrattini,
    Order1024RankFourFiveMixedThirtyTwoResidual]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024)
    (P := Order1024RankFourFiveResidual) (by
      intro P _ hP
      by_cases h16 : RankFiveMixedThirtyTwoNoncentralFrattini P
      · exact ⟨0, h16⟩
      exact ⟨1, hP, h16⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  exact h.trans ((Nat.add_le_add order1024_rank_five_mixed_thirty_two_noncentral_frattini_le
    h1024).trans_eq (by decide +kernel))

/-- The remaining upper-half counts and the smaller order-1024 allowance give the finite seed. -/
theorem finiteCumulative_thirteen_of_mixed_thirty_two_residual
    (h11 : ∑ n ∈ finiteSeedElevenOrders, g n ≤ 381279205683300)
    (h12 : ∑ n ∈ finiteSeedTwelveOrders, g n ≤ 419563840056492951174)
    (h1024 : gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_remaining_counts h11 h12
    (order1024_rank_four_five_residual_le_of_mixed_thirty_two h1024)

end Erdos1160

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_mixed_thirty_two_residual' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_mixed_thirty_two_residual
