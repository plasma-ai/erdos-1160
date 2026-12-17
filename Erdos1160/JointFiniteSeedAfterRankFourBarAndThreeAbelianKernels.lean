module

public import Erdos1160.JointFiniteSeedAfterTwiceSixtyPrimeAndRankFourBar
public import Erdos1160.Order1024RankFiveAbelianKernelCover

/-!
# The exponent-twelve comparison with one rank-five kernel type left
-/

public section

open Finset

namespace Erdos1160

/-- The cyclic-four times elementary-eight Frattini kernel count completes
the order-1024 input to the finite comparison. -/
theorem finiteCumulative_thirteen_of_twice_sixty_prime_orders_and_fourTwoThree_kernel
    (h12 : ∑ n ∈ finiteSeedTwelveAfterTwiceSixtyPrimeOrders, g n ≤ 206578847810818493367)
    (h4 : gWith (RankFiveNoncentralAbelianKernelModel 5) 1024 ≤ 101792074658748293) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_twice_sixty_prime_orders_and_nonElementary_rankFive_count h12
    (gWith_order1024RankFiveNonElementaryAbelianResidual_le_of_fourTwoThree h4)

end Erdos1160

/-- info: 'Erdos1160.finiteCumulative_thirteen_of_twice_sixty_prime_orders_and_fourTwoThree_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_twice_sixty_prime_orders_and_fourTwoThree_kernel
