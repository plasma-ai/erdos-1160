module

public import Erdos1160.FiniteChiefQuotientBounds
import Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.IndexTwoPrimeActions
import Erdos1160.Order264SharpFor792
import Erdos1160.OrderFiveHundredTwentyEightSharp
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderOneHundredNinetyTwoMarkedSharp
import Erdos1160.OrderOneHundredThirtyTwo
import Erdos1160.OrderOneThousandFiftySix
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Erdos1160.PrimeCofactor
import Erdos1160.PrimeTimesSmaller

/-!
# Groups of order 2112

Use solvability and the checked group counts at the proper chief-factor quotients.
-/

public section

open Finset

namespace Erdos1160

private theorem quotient33_le : g 33 ≤ 3 := by
  simpa only [g_prime (by decide : Nat.Prime 3), mul_one] using
    g_prime_mul_le_of_lt (by decide : Nat.Prime 11) (by decide : 0 < 3) (by decide)

private theorem quotient704_le : g 704 ≤ 17088 := by
  have hsmall := g_sixty_four_le_267
  have hunique : ∀ d ∈ (64 : ℕ).divisors, d ≡ 1 [MOD 11] → d = 1 := by decide +kernel
  exact (g_prime_mul_le_of_unique_sylow_count (by decide : Nat.Prime 11) (by decide : Nat.Coprime 11 64)
    (fun d hd => hunique d (Nat.mem_divisors.mpr ⟨hd, by decide⟩))).trans (Nat.mul_le_mul_left _ hsmall)

private def chiefOrders : Finset ℕ := {2, 3, 4, 8, 11, 16, 32, 64}

private def quotientCap : ℕ → ℕ
  | 2 => 9888
  | 3 => 17088
  | 4 => 756
  | 8 => 264
  | 11 => 4361
  | 16 => 98
  | 32 => 4
  | 64 => 3
  | _ => 0

private theorem quotient_count_le (d : ℕ) (hd : d ∈ chiefOrders) : g (2112 / d) ≤ quotientCap d := by
  simp only [chiefOrders, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_one_thousand_fifty_six_le
  · exact quotient704_le
  · exact g_five_hundred_twenty_eight_le_756
  · exact g_two_hundred_sixty_four_le_264
  · exact g_one_hundred_ninety_two_le_4361
  · exact g_one_hundred_thirty_two_le
  · exact g_sixty_six_le_four
  · exact quotient33_le

/-- Groups of order 2112 contribute at most 437,207,308,323 isomorphism classes. -/
theorem g_order2112_le : g 2112 ≤ 437207308323 := by
  have hsolv (G : FiniteGrp.{0}) (hG : Nat.card G = 2112) : Group.IsSolvable G :=
    isSolvable_of_dvd_cumulativeTwelveSimpleDivisorOrder (n := 2112) (by decide +kernel) G (by rw [hG])
  exact (g_le_sum_finiteChiefQuotients (by decide) hsolv chiefOrders (by decide +kernel)
    quotientCap quotient_count_le).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.g_order2112_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2112_le
