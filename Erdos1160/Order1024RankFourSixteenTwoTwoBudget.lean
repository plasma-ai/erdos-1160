module

public import Erdos1160.Order1024RankFourSixteenTwoTwoCover
public import Erdos1160.JointFiniteSeedMixedThirtyTwo

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

/-!
# The mixed cyclic-sixteen order-1024 allowance

The three marked counts give a concrete deduction from the remaining
rank-four and rank-five contribution.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

/-- The group classes left after deducting the mixed cyclic-sixteen rank-four class. -/
def Order1024RankFourFiveSixteenTwoTwoResidual (P : FiniteGrp.{0}) : Prop :=
  Order1024RankFourFiveMixedThirtyTwoResidual P ∧ ¬ RankFourSixteenTwoTwoNoncentralFrattini P

/-- The reference chart allowances sum to the mixed cyclic-sixteen contribution. -/
theorem rank_four_sixteenTwoTwo_classes_le_of_reference_counts
    {M : Fin 3 → Type} [∀ i, Group (M i)]
    (ref : ∀ i, SixteenTwoTwoMarkedReference (M i))
    (cover : SixteenTwoTwoPrimitiveActionCover
      (fun i => (ref i).extension.conjAct (ref i).lift))
    (counts : ∀ i, gWith (SixteenTwoTwoMarkedKernelClass (ref i)) 1024 ≤
      (![866 * 64 ^ 6, 618 * 32 ^ 6, 38 * 32 ^ 6] : Fin 3 → ℕ) i) :
    gWith RankFourSixteenTwoTwoNoncentralFrattini 1024 ≤ 60215441489920 := by
  exact (rank_four_sixteenTwoTwo_classes_le_of_marked_bounds ref cover _ counts).trans
    (by decide +kernel)

/-- The order-1024 residual splits off the normalized cyclic-sixteen contribution. -/
theorem order1024_mixed_thirty_two_residual_le_of_sixteenTwoTwo_residual
    (hclass : gWith RankFourSixteenTwoTwoNoncentralFrattini 1024 ≤ 60215441489920)
    (hrest : gWith Order1024RankFourFiveSixteenTwoTwoResidual 1024 ≤ 18450637292230582) :
    gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![RankFourSixteenTwoTwoNoncentralFrattini, Order1024RankFourFiveSixteenTwoTwoResidual]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024)
    (P := Order1024RankFourFiveMixedThirtyTwoResidual) (by
      intro P _ hp
      by_cases hP : RankFourSixteenTwoTwoNoncentralFrattini P
      · exact ⟨0, hP⟩
      · exact ⟨1, hp, hP⟩)
  simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  exact h.trans ((Nat.add_le_add hclass hrest).trans_eq (by decide +kernel))

end Erdos1160
