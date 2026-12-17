module

public import Erdos1160.OddPartInterval
public import Erdos1160.OddTwentyOneMarkedCount
public import Erdos1160.Order5376Count

import Erdos1160.HigmanClassTwoEffective
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderEightyFour
import all Erdos1160.PointwiseSixArithmetic
import all Erdos1160.PrimeSquareBinaryInterval

/-!
# Strict comparisons at odd part twenty-one

The binary core quotient has order 21, 42 or 84 in the solvable case
and 168 or 336 otherwise. Sum the five estimates at each exponent.
-/

@[expose] public section

namespace Erdos1160.TwentyOne

set_option exponentiation.threshold 512
set_option maxRecDepth 8192

private def tower (r b : ℕ) : ℕ :=
  SquareKernel.kernels r * ((if r ≤ 7 then 27783 else 2 ^ (4 * r + 3)) *
    (2 ^ r.choose 2) ^ b * (2 ^ r) ^ (b + 1).choose 2)

private theorem tower_le {a b c : ℕ} (ha : a ≤ 13) (hb : b ≤ a) (hc : g (2 ^ b * 21) ≤ c) :
    gWith (OddTwentyOneSolvableCoreTower (a - b) b) (2 ^ a * 21) ≤ c * tower (a - b) b := by
  have he : 2 ^ (a - b) * (2 ^ b * 21) = 2 ^ a * 21 := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
  rw [← he]
  exact (oddTwentyOneTower_count_le (a - b) b).trans
    (Nat.mul_le_mul hc (Nat.mul_le_mul_right _ (SquareKernel.kernels_le _ (by omega))))

private theorem solvable_le {a : ℕ} (ha : 2 ≤ a) (ha' : a ≤ 13) :
    gWith (fun G => Group.IsSolvable G) (2 ^ a * 21) ≤
      SquareKernel.kernels a * 2 ^ (4 * a + 5) +
      (12 * tower (a - 1) 1 + 27 * tower (a - 2) 2) := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![OddTwentyOneSolvableCoreTower a 0, OddTwentyOneSolvableCoreTower (a - 1) 1,
      OddTwentyOneSolvableCoreTower (a - 2) 2]
  have h := Higman.gWith_le_sum_of_order_cover F (P := fun G => Group.IsSolvable G)
    (n := 2 ^ a * 21) (by
      intro G hG hs
      rcases oddTwentyOneSolvableCoreTower_cases hG hs with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h.2⟩
      · exact ⟨2, h.2⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  refine h.trans (Nat.add_le_add ?_ (Nat.add_le_add
    (tower_le (b := 1) ha' (by omega) g_forty_two_le_twelve)
    (tower_le (b := 2) ha' ha g_eighty_four_le_twenty_seven)))
  exact (gWith_solvable_odd_twenty_one_tower_le a 0 (by decide)).trans
    (Nat.mul_le_mul_right _ (SquareKernel.kernels_le a ha'))

theorem strict {a : ℕ} (ha : 11 ≤ a) (ha' : a ≤ 13) : g (2 ^ a * 21) < g (2 ^ (a + 5)) := by
  rw [g_eq_solvable_add_nonsolvable]
  have hn := nonsolvable_le (by omega : 4 ≤ a)
    (SquareKernel.kernels_le (a - 3) (by omega)) (SquareKernel.kernels_le (a - 4) (by omega))
  refine lt_of_le_of_lt (Nat.add_le_add (solvable_le (by omega) ha') hn)
    (lt_of_lt_of_le ?_ (Higman.higmanLowerBoundEval_le _))
  interval_cases a <;> decide +kernel

theorem interval {a m : ℕ} (ha : a ≤ 13) (hm : 16 ≤ m) (hn : 2 ^ a * 21 ≤ 2 ^ m) :
    g (2 ^ a * 21) < g (2 ^ m) :=
  strict_of_odd_part_bounds (b := 4) (lo := 11) (by decide) (by decide) ha hm hn
    (fun _ h h' => strict h h')

end Erdos1160.TwentyOne

/-- info: 'Erdos1160.TwentyOne.interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.TwentyOne.interval
