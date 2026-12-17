module

public import Erdos1160.JointFiniteSeedAfterRankFourBarAndThreeAbelianKernels
public import Erdos1160.RankFiveFourTwoThreeClassBound

import all Erdos1160.Order1024RankFiveAbelianKernelCover
import all Erdos1160.RankFiveFourTwoThreeAdmission
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Finish the order-1024 input to the exponent-twelve comparison
-/

public section

open Finset Subgroup

namespace Erdos1160

private theorem rankFiveNoncentralAbelianKernelModel_five_le :
    gWith (RankFiveNoncentralAbelianKernelModel 5) 1024 ≤ 60260925193584640 := by
  refine (Higman.gWith_le_of_order_cover ?_).trans FourTwoThree.gWith_rankFiveFourTwoThreeNoncentral_le
  intro P _ h
  exact ⟨h.1, h.2.2, h.2.1⟩

/-- The four checked kernel counts bound the full non-elementary abelian
rank-five residual at order 1024. -/
theorem gWith_order1024RankFiveNonElementaryAbelianResidual_le :
    gWith Order1024RankFiveNonElementaryAbelianResidual 1024 ≤ 126306067508107141 :=
  gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_fourTwoThree
    (rankFiveNoncentralAbelianKernelModel_five_le.trans (by decide))

/-- The elementary and non-elementary abelian kernel counts cover the
abelian rank-five residual. -/
theorem gWith_order1024AbelianRankFiveResidual_le :
    gWith Order1024AbelianRankFiveResidual 1024 ≤ 128127992635070341 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![Order1024RankFiveElementaryResidual, Order1024RankFiveNonElementaryAbelianResidual]
  have hsplit : gWith Order1024AbelianRankFiveResidual 1024 ≤
      gWith Order1024RankFiveElementaryResidual 1024 +
        gWith Order1024RankFiveNonElementaryAbelianResidual 1024 := by
    have hcover := Higman.gWith_le_sum_of_order_cover F (P := Order1024AbelianRankFiveResidual)
      (n := 1024) (by
        intro G _ hG
        by_cases h : ∀ z : frattini G, z ^ 2 = 1
        · exact ⟨0, hG, h⟩
        · exact ⟨1, hG, h⟩)
    simpa [F, Fin.sum_univ_two] using hcover
  exact hsplit.trans (Nat.add_le_add gWith_order1024RankFiveElementaryResidual_le
    gWith_order1024RankFiveNonElementaryAbelianResidual_le)

/-- The full rank-four and rank-five counts discharge the order-3072 bound. -/
theorem order3072_le_two_pow67 : g 3072 ≤ 2 ^ 67 :=
  order3072_le_two_pow67_of_abelian_rankFive_count gWith_order1024AbelianRankFiveResidual_le

/-- The exponent-twelve comparison now requires only the remaining order subtotal. -/
theorem finiteCumulative_thirteen_of_twice_sixty_prime_orders
    (h12 : ∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders, g n ≤ 206578847810818493367) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_twice_sixty_prime_orders_and_nonElementary_rankFive_count h12
    gWith_order1024RankFiveNonElementaryAbelianResidual_le

end Erdos1160

/-- info: 'Erdos1160.order3072_le_two_pow67' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3072_le_two_pow67

/-- info: 'Erdos1160.finiteCumulative_thirteen_of_twice_sixty_prime_orders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_twice_sixty_prime_orders
