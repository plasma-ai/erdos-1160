module

public import Erdos1160.Definitions

import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import Erdos1160.External.Burnside.Burnside
import Erdos1160.Order1152Count
import Erdos1160.Order1728Count
import Erdos1160.Order864TightCount
import Erdos1160.OrderFiftyFour
import Erdos1160.OrderFourHundredThirtyTwoSharp
import Erdos1160.OrderOneHundredEightSharp
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.OrderTwentySeven
import Erdos1160.OrderTwoHundredSixteenCompatible

/-!
# The group count at order 3456

The refined chief-factor recurrence uses a checked quotient count for
each possible prime-power chief factor at this order.
-/

@[expose] public section

open Finset

namespace Erdos1160

private def order3456ChiefFactors : Finset ℕ :=
  {2, 3, 4, 8, 9, 16, 27, 32, 64, 128}

private theorem order3456ChiefFactors_eq :
    (3456 : ℕ).divisors.filter IsPrimePow = order3456ChiefFactors := by
  rw [← solvableChiefDivisors_eq]
  decide +kernel

private def order3456QuotientCap : ℕ → ℕ
  | 2 => 8379380230428
  | 3 => 12711350332128
  | 4 => 96252704
  | 8 => 669172
  | 9 => 2958358
  | 16 => 2212
  | 27 => 73365
  | 32 => 99
  | 64 => 30
  | 128 => 5
  | _ => 0

private theorem order3456_quotient_count_le {d : ℕ} (hd : d ∈ order3456ChiefFactors) :
    gWith (fun Q => Group.IsSolvable Q) (3456 / d) ≤ order3456QuotientCap d := by
  have h : gWith (fun Q => Group.IsSolvable Q) (3456 / d) ≤ g (3456 / d) :=
    Set.ncard_le_ncard (Set.image_mono fun _ hQ => hQ.1) (classes_finite _)
  refine h.trans ?_
  simp only [order3456ChiefFactors, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_order1728_le
  · exact g_order1152_le
  · exact order864_le_96252704
  · exact g_four_hundred_thirty_two_le_669172
  · exact g_three_hundred_eighty_four_le_2958358
  · exact g_two_hundred_sixteen_le_2212
  · exact g_one_hundred_twenty_eight_le_73365
  · exact g_one_hundred_eight_le_99
  · exact g_fifty_four_le_thirty
  · exact g_twenty_seven_le_five

/-- There are at most 107,222,050,842,355,751,175 groups of order 3456 up to isomorphism. -/
theorem g_order3456_le : g 3456 ≤ 107222050842355751175 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 3456} ⊆
      classesWith (fun Q => Group.IsSolvable Q) 3456 := by
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, ⟨hG, burnside_solvable (p := 2) (q := 3) (a := 7) (b := 3) hG⟩, rfl⟩
  have h := gWith_solvable_le_sum_refined_chief_factors 3456 (by decide)
  rw [order3456ChiefFactors_eq] at h
  calc
    _ ≤ gWith (fun Q => Group.IsSolvable Q) 3456 :=
      Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ ∑ d ∈ order3456ChiefFactors,
        let q := 3456 / d
        gWith (fun Q => Group.IsSolvable Q) q *
          (refinedChiefActionCount d q * d ^ (q.factorization d.minFac + 1).choose 2) := h
    _ ≤ ∑ d ∈ order3456ChiefFactors,
        let q := 3456 / d
        order3456QuotientCap d *
          (refinedChiefActionCount d q * d ^ (q.factorization d.minFac + 1).choose 2) :=
      sum_le_sum fun _ hd => Nat.mul_le_mul_right _ (order3456_quotient_count_le hd)
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.g_order3456_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order3456_le
