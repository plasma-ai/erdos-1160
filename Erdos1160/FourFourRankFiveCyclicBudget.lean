module

public import Erdos1160.FourTimesFourCyclicConjugacy
public import Erdos1160.FourTimesFourRankFiveCoupledCount
import all Erdos1160.FourTimesFourFrattiniAction
import all Erdos1160.FourTimesFourCyclicConjugacy
import all Erdos1160.FourTimesFourRankFiveChartCount
import all Erdos1160.FourTimesFourRankFiveCoupledCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The two cyclic C4 × C4 action budgets

Use the common projection representative and the inversion representative
with their coupled chart bounds.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

/-- The rank-five cyclic nontrivial action on C4 × C4 contributes at most
the sum of the projection and inversion budgets. -/
theorem order512_rank_five_four_four_frattini_index_two_tight_le :
    gWith RankFiveFourFourFrattiniIndexTwo 512 ≤ 1100585369600 := by
  let F (i : Fin 2) := FourFourRankFiveActionChart (fourFourSingleAction (if i = 0 then 1 else 9))
  have hsum := Higman.gWith_le_sum_of_order_cover F (P := RankFiveFourFourFrattiniIndexTwo)
    (n := 512) (fun P hP hr => by
      obtain ⟨i, S, x, hi, hword, ha, hp⟩ := rank_five_four_four_two_cyclic_charts P hP hr
      have hchart : FourFourRankFiveActionChart (fourFourSingleAction i) P := by
        refine ⟨S, x, hword, fun j => ?_⟩
        by_cases hj : j = 0
        · subst j
          exact ha
        · simpa only [fourFourSingleAction, ite_eq_right hj, fourTimesFourAut_zero] using hp j hj
      rcases hi with rfl | rfl
      · exact ⟨0, hchart⟩
      · exact ⟨1, hchart⟩)
  refine hsum.trans ?_
  rw [Fin.sum_univ_two]
  have h₀ : gWith (F 0) 512 ≤ 2 ^ 40 := fourFourSingleAction_one_le
  have h₁ : gWith (F 1) 512 ≤ 2 ^ 30 := fourFourSingleAction_nine_le
  exact Nat.add_le_add h₀ h₁

end Erdos1160

/-- info: 'Erdos1160.order512_rank_five_four_four_frattini_index_two_tight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_five_four_four_frattini_index_two_tight_le
