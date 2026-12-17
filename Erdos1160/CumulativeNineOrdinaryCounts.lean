module

public import Erdos1160.PointwiseNineArithmetic

import all Erdos1160.PointwiseNineArithmetic
import Erdos1160.OrderThirtySharp

/-!
# The regular orders between 256 and 512
-/

@[expose] public section

open Finset

namespace Erdos1160

private def cofactorNineBudget (m : ℕ) : ℕ :=
  if m.Prime then 1
  else if m = 18 then 5
  else if m = 24 then 33
  else if m = 25 then 2
  else if m = 27 then 5
  else if m = 30 then 4
  else if m = 33 then 3
  else if m = 35 then 5
  else if m = 36 then 50
  else if m = 40 then 40
  else if m = 42 then 12
  else if m = 52 then 8
  else if m = 54 then 30
  else if m = 98 then 5
  else if m ≤ 8 then 5 else if m ≤ 16 then 14 else if m ≤ 32 then 95 else 1068

set_option maxHeartbeats 1000000 in
private theorem group_count_le_cofactor_nine_budget {m : ℕ} (hm : 0 < m)
    (hsmall : m ≤ 54 ∨ m = 98) : g m ≤ cofactorNineBudget m := by
  by_cases hp : m.Prime
  · rw [g_prime hp, cofactorNineBudget, ite_eq_left hp]
  rw [cofactorNineBudget, ite_eq_right hp]
  by_cases heq : m = 18
  · rw [ite_eq_left heq]
    subst m
    exact g_eighteen_le_five
  rw [ite_eq_right heq]
  by_cases heq : m = 24
  · rw [ite_eq_left heq]
    subst m
    exact g_twenty_four_le_thirty_three
  rw [ite_eq_right heq]
  by_cases heq : m = 25
  · rw [ite_eq_left heq]
    subst m
    exact (g_prime_sq Nat.prime_five).le
  rw [ite_eq_right heq]
  by_cases heq : m = 27
  · rw [ite_eq_left heq]
    subst m
    exact g_twenty_seven_le_five
  rw [ite_eq_right heq]
  by_cases heq : m = 30
  · rw [ite_eq_left heq]
    subst m
    exact g_thirty_le_four
  rw [ite_eq_right heq]
  by_cases heq : m = 33
  · rw [ite_eq_left heq]
    subst m
    have h := g_prime_mul_le_of_lt (p := 11) (m := 3) (by decide) (by decide) (by decide)
    rw [g_prime Nat.prime_three] at h
    exact h
  rw [ite_eq_right heq]
  by_cases heq : m = 35
  · rw [ite_eq_left heq]
    subst m
    have h := g_prime_mul_le_of_lt (p := 7) (m := 5) Nat.prime_seven (by decide) (by decide)
    rw [g_prime Nat.prime_five] at h
    exact h
  rw [ite_eq_right heq]
  by_cases heq : m = 36
  · rw [ite_eq_left heq]
    subst m
    exact g_thirty_six_le_fifty
  rw [ite_eq_right heq]
  by_cases heq : m = 40
  · rw [ite_eq_left heq]
    subst m
    exact g_forty_le.trans (Nat.mul_le_mul_left _ g_eight_le_five)
  rw [ite_eq_right heq]
  by_cases heq : m = 42
  · rw [ite_eq_left heq]
    subst m
    have h := g_prime_mul_le_of_lt (p := 7) (m := 6) Nat.prime_seven (by decide) (by decide)
    rw [g_six] at h
    exact h
  rw [ite_eq_right heq]
  by_cases heq : m = 52
  · rw [ite_eq_left heq]
    subst m
    have h := g_prime_mul_le_of_lt (p := 13) (m := 4) (by decide) (by decide) (by decide)
    rw [g_four] at h
    exact h
  rw [ite_eq_right heq]
  by_cases heq : m = 54
  · rw [ite_eq_left heq]
    subst m
    exact g_fifty_four_le_thirty
  rw [ite_eq_right heq]
  by_cases heq : m = 98
  · rw [ite_eq_left heq]
    subst m
    exact g_twice_prime_sq_le_five Nat.prime_seven (by decide)
  rw [ite_eq_right heq]
  by_cases hle : m ≤ 8
  · rw [ite_eq_left hle]
    exact (pointwise_le_eight (m := 3) hm hle (by decide)).trans g_eight_le_five
  rw [ite_eq_right hle]
  by_cases hle : m ≤ 16
  · rw [ite_eq_left hle]
    exact (pointwise_le_eight (m := 4) hm hle (by decide)).trans g_sixteen_le_fourteen
  rw [ite_eq_right hle]
  by_cases hle : m ≤ 32
  · rw [ite_eq_left hle]
    exact (pointwise_le_eight (m := 5) hm hle (by decide)).trans g_thirty_two_le_ninety_five
  rw [ite_eq_right hle]
  exact (pointwise_le_eight (m := 6) hm (by omega) (by decide)).trans g_sixty_four_le_1068


private def primeSquareAndCubeNineBudget : ℕ → ℕ
  | 289 => 2
  | 338 => 5
  | 343 => 350
  | 361 => 2
  | 363 => 29282
  | 507 => 57122
  | _ => 0

private theorem group_count_le_prime_square_and_cube_nine_budget {n : ℕ}
    (hn : n ∈ primeSquareAndCubeOrders) : g n ≤ primeSquareAndCubeNineBudget n := by
  simp only [primeSquareAndCubeOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (g_prime_sq (by decide : Nat.Prime 17)).le
  · exact g_twice_prime_sq_le_five (by decide : Nat.Prime 13) (by decide)
  · exact g_prime_cube_le Nat.prime_seven
  · exact (g_prime_sq (by decide : Nat.Prime 19)).le
  · exact g_prime_sq_mul_three_le (by decide : Nat.Prime 11) (by decide)
  · exact g_prime_sq_mul_three_le (by decide : Nat.Prime 13) (by decide)

private def pairNineBudget (x : ℕ × ℕ) : ℕ := x.2 * cofactorNineBudget x.2

private def ordinaryNineBudget (n : ℕ) : ℕ :=
  1 + (if n ∈ primeSquareAndCubeOrders then primeSquareAndCubeNineBudget n else 0) +
    ∑ x ∈ primeCofactorPairs.toFinset with x.1 * x.2 = n, pairNineBudget x

private theorem ordinary_nine_le_budget {n : ℕ} (hn : n ∈ Ico 257 512)
    (he : n ∉ pointwiseNineExceptionalOrders) : g n ≤ ordinaryNineBudget n := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hn
  rcases order_nine_coverage ⟨n, hu⟩ (show 256 < n by omega) with hex | hp | hs | hpairs
  · exact False.elim (he hex)
  · rw [g_prime hp]
    unfold ordinaryNineBudget
    omega
  · have hcount := group_count_le_prime_square_and_cube_nine_budget (n := n) hs
    unfold ordinaryNineBudget
    rw [ite_eq_left hs]
    omega
  obtain ⟨⟨p, m⟩, hpair, hpm⟩ := List.any_eq_true.mp hpairs
  obtain ⟨hprime, hpos, hcop, hsmall, hSylow⟩ := primeCofactorPairs_valid (p, m) hpair
  have heq : p * m = n := beq_iff_eq.mp hpm
  have hg := g_prime_mul_le_of_unique_sylow_count hprime hcop fun d hd hc =>
    hSylow ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hpos hd)⟩ hd hc
  have hmember : (p, m) ∈ primeCofactorPairs.toFinset.filter (fun x => x.1 * x.2 = n) :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr hpair, heq⟩
  have hsum := single_le_sum (f := pairNineBudget) (fun _ _ => Nat.zero_le _) hmember
  rw [heq] at hg
  have hbudget : g n ≤ pairNineBudget (p, m) :=
    hg.trans (Nat.mul_le_mul_left _ (group_count_le_cofactor_nine_budget hpos hsmall))
  unfold ordinaryNineBudget
  exact hbudget.trans (hsum.trans (Nat.le_add_left _ _))

private theorem sum_prime_square_and_cube_nine_budget_le (s : Finset ℕ) :
    (∑ n ∈ s, if n ∈ primeSquareAndCubeOrders then primeSquareAndCubeNineBudget n else 0) ≤ 86763 := by
  rw [← sum_filter]
  calc
    _ ≤ ∑ n ∈ primeSquareAndCubeOrders, primeSquareAndCubeNineBudget n :=
      sum_le_sum_of_subset (fun n hn => (mem_filter.mp hn).2)
    _ = 86763 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem sum_pair_nine_budget_le (s : Finset ℕ) :
    (∑ n ∈ s, ∑ x ∈ primeCofactorPairs.toFinset with x.1 * x.2 = n, pairNineBudget x) ≤ 56000 := by
  simp only [sum_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ x ∈ primeCofactorPairs.toFinset, pairNineBudget x := by
      apply sum_le_sum
      intro x _
      rw [sum_ite_eq]
      split <;> omega
    _ ≤ 56000 := by decide +kernel

/-- The ordinary upper-half orders contribute at most 143018 classes. -/
theorem cumulative_nine_ordinary_upper_half_le :
    ∑ n ∈ Ico 257 512 with n ∉ pointwiseNineExceptionalOrders, g n ≤ 143018 := by
  let s := (Ico 257 512).filter (fun n => n ∉ pointwiseNineExceptionalOrders)
  have hcounts : (∑ n ∈ s, g n) ≤ ∑ n ∈ s, ordinaryNineBudget n :=
    sum_le_sum fun _ hn => ordinary_nine_le_budget (mem_filter.mp hn).1 (mem_filter.mp hn).2
  have hcard : s.card ≤ 255 := (card_filter_le _ _).trans_eq (Nat.card_Ico _ _)
  have hsquare := sum_prime_square_and_cube_nine_budget_le s
  have hpair := sum_pair_nine_budget_le s
  change (∑ n ∈ s, g n) ≤ _
  refine hcounts.trans ?_
  simp only [ordinaryNineBudget, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Nat.mul_one]
  exact Nat.add_le_add (Nat.add_le_add hcard hsquare) hpair

end Erdos1160

/-- info: 'Erdos1160.cumulative_nine_ordinary_upper_half_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cumulative_nine_ordinary_upper_half_le
