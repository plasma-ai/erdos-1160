module

public import Erdos1160.Order1024CenterEightChartCount
public import Erdos1160.JointFiniteSeedAfterSimpleDivisorWeighted3072
import all Erdos1160.Order1024RankFiveNonabelianSmallCenter
import all Erdos1160.Order1024RankFiveRankTwoCenterEight

/-!
# The remaining rank-five residual has an abelian Frattini subgroup
-/

@[expose] public section

set_option autoImplicit false

open Subgroup Finset

namespace Erdos1160

/-- The uncounted rank-five classes whose Frattini group is abelian. -/
def Order1024AbelianRankFiveResidual (P : FiniteGrp.{0}) : Prop :=
  Order1024UncountedRank 5 P ∧ IsMulCommutative (frattini P)

private theorem center_order_options (j : Fin 95) :
    orderThirtyTwoRankCenterSize j ≤ 4 ∨ orderThirtyTwoRankCenterSize j = 8 ∨
      orderThirtyTwoRankCenterSize j = 32 := by
  fin_cases j <;> decide +kernel

/-- Every nonabelian kernel still in the rank-five residual is one of the 21 charts. -/
theorem higherRankCenterEight_of_uncounted_rankFive_nonabelian {P : FiniteGrp.{0}}
    (hP : Nat.card P = 1024) (h : Order1024UncountedRank 5 P)
    (hn : ¬ IsMulCommutative (frattini P)) : RankFiveHigherRankCenterEightFrattini P := by
  have hN := rankFive_frattini_order P hP h.2
  obtain ⟨hl, hu⟩ := rank_bounds_order_thirty_two hN hn
  obtain ⟨j, _, _, ⟨e⟩⟩ := order_thirty_two_low_rank_chart_cover (frattini P) hN hu
  have hc : orderThirtyTwoRankCenterSize j = Nat.card (center (frattini P)) :=
    (card_center_orderThirtyTwoRankModel j).symm.trans (Nat.card_congr (centerCongr e.symm).toEquiv)
  have hopt := center_order_options j
  rw [hc] at hopt
  rcases hopt with hs | hz | hf
  · exact (h.1.1.2 ⟨h.2, hn, hs⟩).elim
  · have hne : Group.rank (frattini P) ≠ 2 := fun hr => h.1.2 ⟨h.2, hr, hz⟩
    exact ⟨h.2, by omega, hz⟩
  · exact (hn (center_eq_top_iff.mp ((center (frattini P)).eq_top_of_card_eq (hf.trans hN.symm)))).elim

theorem order1024_weighted_residual_le_of_rankFive_abelian
    (hremaining : 20 * gWith (Order1024UncountedRank 4) 1024 +
      36 * gWith Order1024AbelianRankFiveResidual 1024 ≤ 6044675416192667336) :
    20 * gWith (Order1024UncountedRank 4) 1024 + 36 * gWith (Order1024UncountedRank 5) 1024 ≤
      36040959558165941960 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![RankFiveHigherRankCenterEightFrattini,
    Order1024AbelianRankFiveResidual]
  have h := Higman.gWith_le_sum_of_order_cover F (P := Order1024UncountedRank 5) (n := 1024) (by
    intro P hP h
    by_cases hcomm : IsMulCommutative (frattini P)
    · exact ⟨1, h, hcomm⟩
    · exact ⟨0, higherRankCenterEight_of_uncounted_rankFive_nonabelian hP h hcomm⟩)
  simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change gWith (Order1024UncountedRank 5) 1024 ≤ gWith RankFiveHigherRankCenterEightFrattini 1024 +
    gWith Order1024AbelianRankFiveResidual 1024 at h
  have hcap := order1024_rankFiveHigherRankCenterEightFrattini_le
  omega

theorem order3072_le_two_pow67_of_rankFive_abelian_residual
    (h : 20 * gWith (Order1024UncountedRank 4) 1024 +
      36 * gWith Order1024AbelianRankFiveResidual 1024 ≤ 6044675416192667336) :
    g 3072 ≤ 2 ^ 67 :=
  order3072_le_two_pow67_of_weighted_residual (order1024_weighted_residual_le_of_rankFive_abelian h)

theorem finiteCumulative_thirteen_of_simple_divisor_orders_and_rankFive_abelian_residual
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSimpleDivisorOrders, g n ≤ 206578847862302808491)
    (h1024 : 20 * gWith (Order1024UncountedRank 4) 1024 +
      36 * gWith Order1024AbelianRankFiveResidual 1024 ≤ 6044675416192667336) : FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_simple_divisor_orders_and_weighted_rank_residual h12
    (order1024_weighted_residual_le_of_rankFive_abelian h1024)

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_thirteen_of_simple_divisor_orders_and_rankFive_abelian_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_simple_divisor_orders_and_rankFive_abelian_residual
