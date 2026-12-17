module

public import Erdos1160.FifteenSolvableSubtotal
public import Erdos1160.FifteenRemainderSocleReduction
public import Erdos1160.FifteenSupportCoverage
public import Erdos1160.Order24576Count
import all Erdos1160.FiniteRangeTransferSieve

/-! # The exponent-fifteen comparison reduced to a single socle subtotal -/

@[expose] public section

open Finset

namespace Erdos1160.FiniteRange

private theorem add_fifteen_class_budgets {solvable nonsolvable : ℕ}
    (hs : solvable ≤ 42777946463715207977764818517799671866168929090)
    (hn : nonsolvable ≤ 59980804212344108496945995886268216657489401160) :
    3 * (13257553630957964722663143679828814372996312565 - 2 ^ 138) + solvable + nonsolvable ≤
      142530366221502029519740485956760301250701675113 := by
  exact (Nat.add_le_add (Nat.add_le_add_left hs _) hn).trans_eq (by decide +kernel)

set_option maxRecDepth 1536 in
/-- The nonsolvable subtotal suffices for the exponent-fifteen comparison. -/
theorem cumulative_fifteen_lt_of_nonsolvable_subtotal
    (hcount : (∑ n ∈ fifteenUnpaidCandidateOrders.filter SeedFourteen.remainingNonsolvable,
      dyadicRowWeight 13 n * gWith (fun G => ¬ Group.IsSolvable G) n) ≤
        59980804212344108496945995886268216657489401160) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  have hsol : (∑ n ∈ fifteenUnpaidCandidateOrders.filter (fun n => 2 ^ 138 < solvableCost 15 n),
      dyadicRowWeight 13 n * gWith (fun G => Group.IsSolvable G) n) ≤
        42777946463715207977764818517799671866168929090 :=
    sum_fifteenUnpaidCandidateOrders_solvable_le (filter_subset _ _)
  apply cumulative_fifteen_lt_of_carry_and_class_subtotals (s := fifteenCandidates)
    (c := 13257553630957964722663143679828814372996312565) order24576_count_le
    (fun _ hn hs => remainder_eq_zero_of_not_mem_fifteenCandidates hn hs)
  dsimp only [fifteenUnpaidCandidateOrders] at hsol hcount
  apply add_fifteen_class_budgets
  · exact hsol
  · exact hcount

/-- Only groups with a simple socle modulo the solvable radical require a further subtotal. -/
theorem cumulative_fifteen_lt_of_single_socle_subtotal
    (hcount : (∑ n ∈ fifteenUnpaidCandidateOrders.filter SeedFourteen.remainingNonsolvable,
      dyadicRowWeight 13 n * gWith SeedFourteen.HasSimpleRadicalSocle n) ≤
        59980804212344108496945957035484364982453399200) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  apply cumulative_fifteen_lt_of_nonsolvable_subtotal
  have hs : fifteenUnpaidCandidateOrders.filter SeedFourteen.remainingNonsolvable ⊆ fifteenCandidates := by
    intro n hn
    exact (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hn).1).2).1
  have hw : ∀ n ∈ SeedFifteen.twoSocleOrders, dyadicRowWeight 13 n ≤ 2 := by
    intro n hn
    simp only [SeedFifteen.twoSocleOrders, mem_insert, mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact (weighted_nonsolvable_le_single_socle hs (dyadicRowWeight 13) hw).trans
    ((Nat.add_le_add_right hcount _).trans_eq (by decide +kernel))

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_lt_of_nonsolvable_subtotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_lt_of_nonsolvable_subtotal

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_lt_of_single_socle_subtotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_lt_of_single_socle_subtotal
