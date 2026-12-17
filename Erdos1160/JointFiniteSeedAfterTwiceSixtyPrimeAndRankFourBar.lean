module

public import Erdos1160.JointFiniteSeedAfterTwiceSixtyPrimeOrders
public import Erdos1160.Order1024RankFiveElementaryThirtyTwo
public import Erdos1160.Order1024RankFourBarCount

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The exponent-twelve comparison after the rank-four count
-/

public section

open Finset Subgroup

namespace Erdos1160

/-- The complete rank-four count leaves only the non-elementary abelian
rank-five classes in the order-1024 input. -/
theorem finiteCumulative_thirteen_of_twice_sixty_prime_orders_and_nonElementary_rankFive_count
    (h12 : ∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders, g n ≤ 206578847810818493367)
    (h1024 : gWith Order1024RankFiveNonElementaryAbelianResidual 1024 ≤ 126306067508107141) :
    FiniteCumulative 13 := by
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
  have hab := hsplit.trans (Nat.add_le_add gWith_order1024RankFiveElementaryResidual_le h1024)
  exact finiteCumulative_thirteen_of_simple_divisor_orders_and_abelian_rankFive_count
    (finiteSeedTwelve_sum_le_of_sylow_kernel_orders
      (finiteSeedTwelve_sum_le_of_small_sylow_image_orders
        (finiteSeedTwelve_sum_le_of_twice_sixty_prime_orders h12))) hab

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_thirteen_of_twice_sixty_prime_orders_and_nonElementary_rankFive_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_twice_sixty_prime_orders_and_nonElementary_rankFive_count
