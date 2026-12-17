module

public import Erdos1160.FiniteChiefQuotientBounds
import Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.IndexTwoPrimeActions
import Erdos1160.OrderFiveHundredSixty
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderFourHundredFortyEightSharp
import Erdos1160.OrderOneThousandOneHundredTwenty
import Erdos1160.OrderThreeHundredTwentySharp
import Erdos1160.OrderTwoHundredEighty
import Erdos1160.PrimeCofactor
import Erdos1160.PrimeTimesSmaller

/-!
# Groups of order 2240

Use solvability and the checked group counts at the proper chief-factor quotients.
-/

public section

open Finset

namespace Erdos1160

private theorem quotient35_le : g 35 ≤ 5 := by
  simpa only [g_prime (by decide : Nat.Prime 5), mul_one] using
    g_prime_mul_le_of_lt (by decide : Nat.Prime 7) (by decide : 0 < 5) (by decide)

private theorem quotient140_le : g 140 ≤ 160 := by
  have hsmall : g 20 ≤ 8 := by
    simpa only [g_four] using g_prime_mul_le_of_lt Nat.prime_five (by decide : 0 < 4) (by decide)
  have hunique : ∀ d ∈ (20 : ℕ).divisors, d ≡ 1 [MOD 7] → d = 1 := by decide +kernel
  exact (g_prime_mul_le_of_unique_sylow_count (by decide : Nat.Prime 7) (by decide : Nat.Coprime 7 20)
    (fun d hd => hunique d (Nat.mem_divisors.mpr ⟨hd, by decide⟩))).trans (Nat.mul_le_mul_left _ hsmall)

private def chiefOrders : Finset ℕ := {2, 4, 5, 7, 8, 16, 32, 64}

private def quotientCap : ℕ → ℕ
  | 2 => 278400
  | 4 => 8064
  | 5 => 77964
  | 7 => 83288
  | 8 => 2850
  | 16 => 160
  | 32 => 4
  | 64 => 5
  | _ => 0

private theorem quotient_count_le (d : ℕ) (hd : d ∈ chiefOrders) : g (2240 / d) ≤ quotientCap d := by
  simp only [chiefOrders, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_one_thousand_one_hundred_twenty_le
  · exact g_five_hundred_sixty_le
  · exact g_four_hundred_forty_eight_le_77964
  · exact g_three_hundred_twenty_le_83288
  · exact g_two_hundred_eighty_le
  · exact quotient140_le
  · exact g_seventy_le_four
  · exact quotient35_le

/-- Groups of order 2240 contribute at most 4,953,668,306,607 isomorphism classes. -/
theorem g_order2240_le : g 2240 ≤ 4953668306607 := by
  have hsolv (G : FiniteGrp.{0}) (hG : Nat.card G = 2240) : Group.IsSolvable G :=
    isSolvable_of_dvd_cumulativeTwelveSimpleDivisorOrder (n := 2240) (by decide +kernel) G (by rw [hG])
  exact (g_le_sum_finiteChiefQuotients (by decide) hsolv chiefOrders (by decide +kernel)
    quotientCap quotient_count_le).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.g_order2240_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2240_le
