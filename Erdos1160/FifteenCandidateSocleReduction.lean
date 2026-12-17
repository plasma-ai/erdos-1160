module

public import Erdos1160.SeedFifteenTwoSocleCharge
public import Erdos1160.FifteenCandidateOrders

/-! # Nonsolvable radical-socle reduction on the exponent-fifteen candidate orders -/

public section

open Finset Erdos1160.SeedFourteen Erdos1160.SeedFifteen
namespace Erdos1160.FiniteRange

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem candidate_interval {n : ℕ} (hn : n ∈ fifteenCandidates) :
    16384 < n ∧ n < 32768 ∧ n ≠ 19683 := by
  have h : fifteenCandidateList.all (fun n => decide (16384 < n ∧ n < 32768 ∧ n ≠ 19683)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h n (List.mem_toFinset.mp hn))

theorem twoSocleOrders_subset_fifteenCandidates : twoSocleOrders ⊆ fifteenCandidates := by
  intro n hn
  change n ∈ fifteenCandidateList.toFinset
  rw [List.mem_toFinset]
  simp only [twoSocleOrders,mem_insert,mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem fifteenCandidates_two_socle_charge :
    (∑ n ∈ fifteenCandidates, twoSocleRowCharge n) = 19425391925837518000980 := by
  have hz (n : ℕ) (hn : n ∈ fifteenCandidates) (h : n ∉ twoSocleOrders) : twoSocleRowCharge n = 0 := by
    have hb := candidate_interval hn
    rw [← twoSocleLiftCharge_eq_row hb.1 hb.2.1.le,twoSocleLiftCharge_eq_zero hb.1 hb.2.1.le h]
  rw [← sum_subset twoSocleOrders_subset_fifteenCandidates hz]
  decide +kernel

theorem fifteenCandidates_nonsolvable_le_single_socle :
    (∑ n ∈ fifteenCandidates, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      (∑ n ∈ fifteenCandidates, gWith HasSimpleRadicalSocle n) + 19425391925837518000980 := by
  have h := sum_le_sum (s := fifteenCandidates) (fun _ hn => nonsolvable_le_single_socle_add_row (candidate_interval hn).1 (candidate_interval hn).2.1.le)
  rwa [sum_add_distrib,fifteenCandidates_two_socle_charge] at h

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.fifteenCandidates_nonsolvable_le_single_socle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.fifteenCandidates_nonsolvable_le_single_socle
