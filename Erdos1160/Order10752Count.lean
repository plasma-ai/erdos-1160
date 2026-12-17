module

public import Erdos1160.Order5376Count
import all Erdos1160.Order1152MixedCoreCounts
import all Erdos1160.Order5376Count
import all Erdos1160.Order3584Count
import all Erdos1160.PointwiseSixArithmetic
import Erdos1160.Order256RankBudget
import Erdos1160.OrderEightyFour
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp

public section

open Finset

namespace Erdos1160

/-- The three possible core quotients have orders 21, 42 and 84. -/
theorem gWith_order10752_solvable_le :
    gWith (fun G => Group.IsSolvable G) 10752 ≤ 56221788105617328155375911829504 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![OddTwentyOneSolvableCoreTower 9 0, OddTwentyOneSolvableCoreTower 8 1,
      OddTwentyOneSolvableCoreTower 7 2]
  have hcover := Higman.gWith_le_sum_of_order_cover (P := fun G => Group.IsSolvable G) F (n := 10752) (by
    intro G hG hs
    rcases oddTwentyOneSolvableCoreTower_cases (a := 9) hG hs with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h.2⟩
    · exact ⟨2, h.2⟩)
  have h0 : gWith (F 0) 10752 ≤ 618970019642690137449562112 :=
    tower_zero_count_le (r := 9) order512_le_two_pow48 (by decide +kernel)
  have h1 : gWith (F 1) 10752 ≤ 55713569207635580271934593564672 :=
    order1152_core_mul_le (oddTwentyOneTower_count_le 8 1)
      g_forty_two_le_twelve order256_count_le_1966301197 (by decide +kernel)
  have h2 : gWith (F 2) 10752 ≤ 507599927962105193303868702720 :=
    order1152_core_mul_le (oddTwentyOneTower_count_le 7 2)
      g_eighty_four_le_twenty_seven g_one_hundred_twenty_eight_le_73365 (by decide +kernel)
  refine hcover.trans ?_
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  exact Nat.add_le_add h0 (Nat.add_le_add h1 h2)

end Erdos1160

/-- info: 'Erdos1160.gWith_order10752_solvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order10752_solvable_le
