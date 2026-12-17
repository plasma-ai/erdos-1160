module

public import Erdos1160.RankFiveThirtyTwoLineCount
public import Erdos1160.RankFiveThirtyTwoLineMarking
public import Erdos1160.JointFiniteSeedAfterRankFivePivot

/-!
# Removing the common-line elementary actions from the weighted residual
-/

@[expose] public section

open GroupExtension Finset

namespace Erdos1160

/-- A nontrivial elementary Frattini action whose deviations have a common image line. -/
def RankFiveElementaryCommonLineExtension (P : FiniteGrp.{0}) : Prop :=
  IsPGroup 2 P ∧ ∃ S : GroupExtension RankFiveThirtyTwoLineKernel P RankFiveThirtyTwoLineQuotient,
    S.inl.range = frattini P ∧ S.quotientActionOfCommKernel ≠ 1 ∧ ∃ u : Fin 5 → ZMod 2, u ≠ 0 ∧
      ∀ q, LinearMap.range (rankFiveThirtyTwoDeviation (S.quotientActionOfCommKernel q)) ≤
        Submodule.span (ZMod 2) {u} ∧ rankFiveThirtyTwoDeviation (S.quotientActionOfCommKernel q) u = 0

theorem gWith_rankFiveElementaryCommonLineExtension_le (n : ℕ) :
    gWith RankFiveElementaryCommonLineExtension n ≤ 1145691116142592 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![RankFiveThirtyTwoLineActionChart 2, RankFiveThirtyTwoLineActionChart 3, RankFiveThirtyTwoLineActionChart 4]
  have hc := Higman.gWith_le_sum_of_order_cover F (P := RankFiveElementaryCommonLineExtension) (n := n) (by
    rintro P _ ⟨hp,S,hΦ,hn,u,hu,hD⟩
    obtain ⟨r,hr,hrP⟩ := exists_rankFiveThirtyTwoLineActionChart_of_common_image_line P hp S hΦ hn u hu hD
    rcases hr with rfl | rfl | rfl
    · exact ⟨0,hrP⟩
    · exact ⟨1,hrP⟩
    · exact ⟨2,hrP⟩)
  simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  have h₂ := gWith_rankFiveThirtyTwoLineActionChart_le 2 (Or.inl rfl) n
  have h₃ := gWith_rankFiveThirtyTwoLineActionChart_le 3 (Or.inr (Or.inl rfl)) n
  have h₄ := gWith_rankFiveThirtyTwoLineActionChart_le 4 (Or.inr (Or.inr rfl)) n
  exact hc.trans ((Nat.add_le_add h₂ (Nat.add_le_add h₃ h₄)).trans (by decide))

/-- The residual after both the double transpositions and the common-line actions. -/
def Order1024AfterRankFiveCommonLine (P : FiniteGrp.{0}) : Prop :=
  Order1024AfterRankFivePivot P ∧ ¬ RankFiveElementaryCommonLineExtension P

theorem order1024_after_pivot_le_after_common_line :
    gWith Order1024AfterRankFivePivot 1024 ≤
      gWith Order1024AfterRankFiveCommonLine 1024 + 1145691116142592 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![Order1024AfterRankFiveCommonLine, RankFiveElementaryCommonLineExtension]
  have hc := Higman.gWith_le_sum_of_order_cover F (P := Order1024AfterRankFivePivot) (n := 1024) (by
    intro P _ hp
    by_cases h : RankFiveElementaryCommonLineExtension P
    · exact ⟨1,h⟩
    · exact ⟨0,hp,h⟩)
  simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
  exact hc.trans (Nat.add_le_add_left (gWith_rankFiveElementaryCommonLineExtension_le 1024) _)

theorem finiteCumulative_thirteen_of_sylow_kernel_orders_and_after_rankFive_commonLine
    (h12 : ∑ n ∈ finiteSeedTwelveAfterSylowKernelOrders, g n ≤ 206578847862261327479)
    (h1024 : 20 * gWith Order1024RankFourLargeCenterResidual 1024 +
      36 * gWith Order1024AfterRankFiveCommonLine 1024 ≤ 5757503985832644296) : FiniteCumulative 13 := by
  apply finiteCumulative_thirteen_of_sylow_kernel_orders_and_after_rankFive_pivot h12
  have hc := order1024_after_pivot_le_after_common_line
  omega

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_thirteen_of_sylow_kernel_orders_and_after_rankFive_commonLine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_sylow_kernel_orders_and_after_rankFive_commonLine
