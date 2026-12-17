module

public import Erdos1160.CumulativePredecessor
public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.OrderOneHundredNinetyTwoRankBudget
public import Erdos1160.PointwiseEightArithmetic
public import Erdos1160.HigmanDisjointCount
public import Erdos1160.OrderOneHundredEighty
public import Erdos1160.OrderOneHundredFifty
public import Erdos1160.OrderSixtyFourCount
public import Erdos1160.OrderTwoHundredFiftyTwo

import Erdos1160.OrderOneHundredThirtyTwo
import Erdos1160.OrderSixtyFourRankFiveCount
import Erdos1160.OrderTwoHundredTen
import Erdos1160.PrimeSquareSylowSplitCount
import all Erdos1160.PointwiseEightArithmetic

@[expose] public section

open Finset

namespace Erdos1160

open Higman

private def cofactorEightBudget : ℕ → ℕ
  | 2 => 2 | 3 => 3 | 4 => 8 | 5 => 5 | 6 => 12 | 7 => 7 | 8 => 40 | 9 => 18
  | 10 => 20 | 11 => 11 | 12 => 84 | 13 => 13 | 14 => 28 | 15 => 15 | 16 => 224
  | 18 => 90 | 20 => 160 | 21 => 63 | 25 => 50 | 26 => 52 | 27 => 135 | 49 => 98
  | _ => 0

private theorem cofactor_eight_le_budget (m : ℕ) (hm : m ∈ smallCofactors) :
    m * g m ≤ cofactorEightBudget m := by
  simp only [smallCofactors, mem_insert, mem_singleton] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h <;> subst m
  · rw [g_prime Nat.prime_two]; decide
  · rw [g_prime Nat.prime_three]; decide
  · rw [g_four]; decide
  · rw [g_prime Nat.prime_five]; decide
  · rw [g_six]; decide
  · rw [g_prime Nat.prime_seven]; decide
  · exact Nat.mul_le_mul_left 8 g_eight_le_five
  · rw [g_nine]; decide
  · rw [show g 10 = 2 from g_twice_prime Nat.prime_five (by decide)]; decide
  · rw [g_prime (by decide : Nat.Prime 11)]; decide
  · exact Nat.mul_le_mul_left 12 g_twelve_le_seven
  · rw [g_prime (by decide : Nat.Prime 13)]; decide
  · rw [show g 14 = 2 from g_twice_prime Nat.prime_seven (by decide)]; decide
  · rw [g_fifteen]; decide
  · exact Nat.mul_le_mul_left 16 g_sixteen_le_fourteen
  · exact Nat.mul_le_mul_left 18 g_eighteen_le_five
  · have h := g_prime_mul_le_of_lt (m := 4) Nat.prime_five (by decide) (by decide)
    rw [g_four] at h
    exact Nat.mul_le_mul_left 20 h
  · have h := g_prime_mul_le_of_lt (m := 3) Nat.prime_seven (by decide) (by decide)
    rw [g_prime Nat.prime_three] at h
    exact Nat.mul_le_mul_left 21 h
  · rw [show g 25 = 2 from g_prime_sq Nat.prime_five]; decide
  · rw [show g 26 = 2 from g_twice_prime (by decide : Nat.Prime 13) (by decide)]; decide
  · rw [g_twenty_seven]; decide
  · rw [show g 49 = 2 from g_prime_sq Nat.prime_seven]; decide

private noncomputable def ordinaryEightBudget (n : ℕ) : ℕ :=
  if n.Prime then 1
  else if n = 169 then 2
  else if n = 242 then 5
  else ((primeCofactorPairs.filter (fun x => x.1 * x.2 == n)).map
    (fun x => cofactorEightBudget x.2)).sum

private theorem ordinary_eight_le_budget {n : ℕ} (hn : n ∈ Ico 129 256)
    (he : n ∉ pointwiseEightExceptionalOrders) : g n ≤ ordinaryEightBudget n := by
  have hl := (mem_Ico.mp hn).1
  have hu := (mem_Ico.mp hn).2
  by_cases hp : n.Prime
  · simp [ordinaryEightBudget, hp, g_prime]
  by_cases h169 : n = 169
  · subst n
    rw [show g 169 = 2 from g_prime_sq (by decide : Nat.Prime 13)]
    simp [ordinaryEightBudget, hp]
  by_cases h242 : n = 242
  · subst n
    simpa [ordinaryEightBudget, hp] using g_twice_prime_sq_le_five (by decide : Nat.Prime 11) (by decide)
  have hpairs := order_eight_coverage ⟨n, hu⟩ (show 128 < n by omega)
  rcases hpairs with hex | hpr | h169' | h242' | hpairs
  · exact (he hex).elim
  · exact (hp hpr).elim
  · exact (h169 h169').elim
  · exact (h242 h242').elim
  obtain ⟨⟨p, m⟩, hpair, hpm⟩ := List.any_eq_true.mp hpairs
  obtain ⟨hprime, hpos, hcop, hcofactor, hSylow⟩ := primeCofactorPairs_valid (p, m) hpair
  have heq : p * m = n := beq_iff_eq.mp hpm
  have hg := g_prime_mul_le_of_unique_sylow_count hprime hcop fun d hd hc =>
    hSylow ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hpos hd)⟩ hd hc
  have hmember : cofactorEightBudget m ∈
      (primeCofactorPairs.filter (fun x => x.1 * x.2 == n)).map
        (fun x => cofactorEightBudget x.2) :=
    List.mem_map.mpr ⟨(p, m), List.mem_filter.mpr ⟨hpair, hpm⟩, rfl⟩
  have hsum := Multiset.le_sum_of_mem (show cofactorEightBudget m ∈
    (↑((primeCofactorPairs.filter (fun x => x.1 * x.2 == n)).map
      (fun x => cofactorEightBudget x.2)) : Multiset ℕ) from hmember)
  rw [heq] at hg
  rw [ordinaryEightBudget, ite_eq_right hp, ite_eq_right h169, ite_eq_right h242]
  exact hg.trans ((cofactor_eight_le_budget m hcofactor).trans hsum)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
/-- The ordinary orders in the upper half contribute at most 2498 classes. -/
theorem cumulative_eight_ordinary_upper_half_le :
    ∑ n ∈ Ico 129 256 with n ∉ pointwiseEightExceptionalOrders, g n ≤ 2498 := by
  calc
    _ ≤ ∑ n ∈ Ico 129 256 with n ∉ pointwiseEightExceptionalOrders, ordinaryEightBudget n :=
      sum_le_sum fun _ hn => ordinary_eight_le_budget (mem_filter.mp hn).1 (mem_filter.mp hn).2
    _ = 2498 := by decide +kernel

/-- The exceptional orders whose checked counts enter the upper-half budget. -/
noncomputable def cumulativeEightKnownExceptionalOrders : Finset ℕ := {132, 150, 180, 210, 225, 252}

/-- The exceptional upper-half orders left out of the explicit cumulative budget. -/
noncomputable def cumulativeEightUnbudgetedOrders : Finset ℕ :=
  pointwiseEightExceptionalOrders \ cumulativeEightKnownExceptionalOrders

private theorem cumulative_eight_known_exceptional_le :
    ∑ n ∈ cumulativeEightKnownExceptionalOrders, g n ≤ 4419 := by
  unfold cumulativeEightKnownExceptionalOrders
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]
  have h132 := g_one_hundred_thirty_two_le
  have h150 := g_one_hundred_fifty_le
  have h180 := g_one_hundred_eighty_le
  have h210 := g_two_hundred_ten_le
  have h225 := g_two_hundred_twenty_five_le
  have h252 := g_two_hundred_fifty_two_le
  omega

/-- A bound for the remaining thirteen exceptional orders, together with
the subtotal below 128 omitting 64, suffices for strict comparison at exponent eight. -/
theorem cumulative_eight_of_remaining_budget
    (h : cumulativeWithoutPredecessor 7 +
      (∑ n ∈ cumulativeEightUnbudgetedOrders, g n) ≤ 12935) :
    ∑ n ∈ Ico 1 (2 ^ 8), g n < g (2 ^ 8) := by
  have hgap := lt_disjoint_higman_gap_of_certificate 5 3 20920 (by decide) (by decide) (by decide +kernel)
  change 20920 < g 256 - g 128 at hgap
  apply cumulative_lt_of_without_predecessor_lt (m := 8) (by decide)
  have hknown : cumulativeEightKnownExceptionalOrders ⊆ pointwiseEightExceptionalOrders := by decide
  have hsubset : pointwiseEightExceptionalOrders ⊆ Ico 129 256 := by
    intro n hn
    simp only [pointwiseEightExceptionalOrders, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact mem_Ico.mpr (by decide)
  have hfilter : (Ico 129 256).filter (fun n => ¬ n ∉ pointwiseEightExceptionalOrders) =
      pointwiseEightExceptionalOrders := by
    ext n
    simp only [mem_filter, not_not]
    exact ⟨And.right, fun hn => ⟨hsubset hn, hn⟩⟩
  have hsplit := sum_filter_add_sum_filter_not (Ico 129 256)
    (fun n => n ∉ pointwiseEightExceptionalOrders) g
  rw [hfilter, ← sum_sdiff hknown (f := g)] at hsplit
  have hother := cumulative_eight_ordinary_upper_half_le
  have heasy := cumulative_eight_known_exceptional_le
  have h64 := g_sixty_four_le_1068
  unfold cumulativeEightUnbudgetedOrders at h
  rw [show 8 = 7 + 1 by decide, cumulativeWithoutPredecessor_succ (by decide)]
  simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceSub]
  omega

end Erdos1160

/-- info: 'Erdos1160.cumulative_eight_of_remaining_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_eight_of_remaining_budget
