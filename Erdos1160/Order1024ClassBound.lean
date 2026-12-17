module

public import Erdos1160.JointFiniteSeedAfterAbelianRankFiveKernels
import all Erdos1160.Order3072RankWeighted

/-!
# The group count at order 1024
-/

public section

open Finset

namespace Erdos1160

/-- The checked rank-four and rank-five residual counts bound the full
number of isomorphism classes at order 1024. -/
theorem order1024_classes_le_two_pow60 : g 1024 ≤ 2 ^ 60 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![fun P => ¬ Order1024RankFourFiveRankTwoCenterEightResidual P,
      Order1024UncountedRank 4, Order1024UncountedRank 5]
  have hcover := Higman.gWith_le_sum_of_order_cover F (n := 1024) (P := fun _ => True) (by
    intro P _ _
    by_cases h : Order1024RankFourFiveRankTwoCenterEightResidual P
    · rcases residual_rank h with hr | hr
      · exact ⟨1, h, hr⟩
      · exact ⟨2, h, hr⟩
    · exact ⟨0, h⟩)
  have h4 : gWith (Order1024UncountedRank 4) 1024 ≤ 71603384066506752 :=
    (Higman.gWith_le_of_order_cover (fun _ _ h => h.2)).trans order1024_rank_four_le_71603384066506752
  have hweight := order1024_weighted_residual_le_of_rankFive_abelian
    (order1024_abelian_weighted_residual_of_rank_four_bound order1024_rank_four_le_71603384066506752
      gWith_order1024AbelianRankFiveResidual_le)
  have h5 : gWith (Order1024UncountedRank 5) 1024 ≤ 1001137765504609498 := by omega
  have htotal : (g 1024) ≤ gWith (fun P => ¬ Order1024RankFourFiveRankTwoCenterEightResidual P) 1024 +
      (gWith (Order1024UncountedRank 4) 1024 + gWith (Order1024UncountedRank 5) 1024) := by
    simpa only [F, g, gWith, and_true, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one] using hcover
  exact htotal.trans ((Nat.add_le_add covered_models_le (Nat.add_le_add h4 h5)).trans (by decide))

end Erdos1160

/--
info: 'Erdos1160.order1024_classes_le_two_pow60' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_classes_le_two_pow60
