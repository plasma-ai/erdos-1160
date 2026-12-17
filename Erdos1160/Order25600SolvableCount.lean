module

public import Erdos1160.Order25600CoreQuotients
import Erdos1160.Order1024ClassBound
import all Erdos1160.Order3584Count
import Erdos1160.Order256RankBudget
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Erdos1160.OrderThirtyTwoRootMerge
import Erdos1160.OrderFourHundredSharp
import Erdos1160.OrderTwoHundredSharp
import Erdos1160.OrderHundredSharp
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PrimeSquareAndFifteen

/-! # The solvable class count at order 25600 -/

@[expose] public section

namespace Erdos1160.Order25600

theorem solvable_le :
    gWith (fun G => Group.IsSolvable G) 25600 ≤ 103712560214897884925990200794595459072000 := by
  let kernels : Fin 6 → ℕ := ![2^60, 2^48, 1966301197, 73365, 267, 51]
  let quotients : Fin 6 → ℕ := ![2, 5, 16, 768, 124160, 250000]
  have hK (u : Fin 6) : g (2^(10-u.val)) ≤ kernels u := by
    fin_cases u
    · exact order1024_classes_le_two_pow60
    · exact order512_le_two_pow48
    · exact order256_count_le_1966301197
    · exact g_one_hundred_twenty_eight_le_73365
    · exact g_sixty_four_le_267
    · exact g_thirty_two_le_fifty_one
  have hQ (u : Fin 6) : min (g (25*2^u.val)) 250000 ≤ quotients u := by
    fin_cases u
    · exact (min_le_left _ _).trans (g_prime_sq Nat.prime_five).le
    · exact (min_le_left _ _).trans g_fifty_le_five
    · exact (min_le_left _ _).trans g_hundred_le_sixteen
    · exact (min_le_left _ _).trans g_two_hundred_le_768
    · exact (min_le_left _ _).trans g_four_hundred_le_124160
    · exact min_le_right _ _
  exact solvable_core_bound.trans ((Finset.sum_le_sum (fun (u : Fin 6) _ =>
    Nat.mul_le_mul (hQ u) (Nat.mul_le_mul_right (cost (10-u.val) u.val (min 3 u.val))
      (hK u)))).trans_eq (by decide +kernel))

theorem solvable_le_two_pow_138 : gWith (fun G => Group.IsSolvable G) 25600 ≤ 2^138 :=
  solvable_le.trans (by decide +kernel)

end Erdos1160.Order25600
