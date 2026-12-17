module

public import Erdos1160.SmallTernaryHallCoreCounts
public import Erdos1160.SeedFourteenSolvableChiefRecurrence
import Erdos1160.Order1728Count
import Erdos1160.Order864TightCount
import Erdos1160.OrderFourHundredThirtyTwoSharp
import Erdos1160.OrderTwoHundredSixteenCompatible
import Erdos1160.OrderOneHundredEightSharp
import Erdos1160.OrderFiftyFour
import Erdos1160.OrderTwentySeven
import Erdos1160.Order4608CoreCount
import Erdos1160.Order1536Count
import all Erdos1160.Order3584Count

public section

open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

private theorem solvable_le_of_group_count {n z : ℕ} (h : g n ≤ z) :
    gWith (fun G => Group.IsSolvable G) n ≤ z :=
  (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite n)).trans h

/-- The solvable order-13824 row after counting its two largest binary chief quotients. -/
theorem order13824_solvable_count_le :
    gWith (fun G => Group.IsSolvable G) 13824 ≤ 649706426045922352573441825793528967 :=
  solvable_le_of_chief_edges [(2, 1133723551691667893046571),
    (4, 1759806708287961),
    (8, 8379380230428),
    (16, 96252704),
    (32, 669172),
    (64, 2212),
    (128, 99),
    (256, 30),
    (512, 5),
    (3, 35098644776886993734860800),
    (9, 562949953421312),
    (27, 281474976710656)] (by decide)
    (chiefDivisorSet_of_factors [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3]
      (by decide) (by decide +kernel) (by decide +kernel))
    ⟨Or.inr (solvable_le_of_group_count order6912_ranked_core_count_le),
      Or.inr (solvable_le_of_group_count order3456_ranked_core_count_le),
      Or.inr (solvable_le_of_group_count g_order1728_le),
      Or.inr (solvable_le_of_group_count order864_le_96252704),
      Or.inr (solvable_le_of_group_count g_four_hundred_thirty_two_le_669172),
      Or.inr (solvable_le_of_group_count g_two_hundred_sixteen_le_2212),
      Or.inr (solvable_le_of_group_count g_one_hundred_eight_le_99),
      Or.inr (solvable_le_of_group_count g_fifty_four_le_thirty),
      Or.inr (solvable_le_of_group_count g_twenty_seven_le_five),
      Or.inr (solvable_le_of_group_count order4608_count_le),
      Or.inr (solvable_le_of_group_count order1536_le_two_pow49),
      Or.inr (solvable_le_of_group_count order512_le_two_pow48), trivial⟩ (by decide +kernel)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.order13824_solvable_count_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.order13824_solvable_count_le
