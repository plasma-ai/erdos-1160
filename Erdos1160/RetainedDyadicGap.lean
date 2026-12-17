module

public import Erdos1160.CumulativePredecessor
public import Erdos1160.HigmanCount
import all Erdos1160.OrderFiveHundredTwelveDisjointLower

/-! # Summing the retained Higman count over every quotient dimension -/

@[expose] public section

open Finset

namespace Erdos1160.Higman

/-- The spanning-family count after the bad-direction allowance, divided by the maximum orbit size and rounded up. -/
def retainedRankLower (d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  let retained := (∏ i : Fin k, (2 ^ D - 2 ^ i.val)) - (2 ^ d - 1) * 2 ^ (k * (D - d))
  if k ≤ D ∧ 0 < retained then (retained - 1) / (glCard d * glCard k) + 1 else 0

/-- Distinct quotient dimensions count disjoint classes outside the image of doubling. -/
def retainedDyadicGap (m : ℕ) : ℕ := ∑ d ∈ range (m + 1), retainedRankLower d (m - d)

theorem retainedDyadicGap_le {m : ℕ} (hm : 0 < m) :
    retainedDyadicGap m ≤ g (2 ^ m) - g (2 ^ (m - 1)) := by
  classical
  let S := range (m + 1)
  let T (d : ℕ) := retainedHigmanClasses d (m - d)
  have hpos (n : ℕ) : 0 < glCard n := prod_pos fun i _ =>
    Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) i.isLt)
  have hl (d k : ℕ) : retainedRankLower d k ≤ #(retainedHigmanClasses d k) := by
    unfold retainedRankLower
    dsimp only
    split
    · rename_i h
      apply Nat.succ_le_of_lt
      apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (hpos d) (hpos k))).mpr
      rw [Nat.mul_comm (#(retainedHigmanClasses d k)) (glCard d * glCard k)]
      have hh := retained_higman_count d k h.1
      omega
    · exact Nat.zero_le _
  calc
    _ ≤ ∑ d ∈ S, #(T d) := sum_le_sum fun d _ => hl d (m - d)
    _ ≤ (outsideDoubleClasses m).ncard := by
      refine sum_card_le_of_disjoint_cover (outsideDoubleClasses_finite m)
        (fun _ _ _ _ hne => retained_higman_classes_disjoint hne) ?_
      intro d hd
      exact retained_higman_classes_in_gap (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hd)))
    _ = _ := ncard_outsideDoubleClasses m hm

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.retainedDyadicGap_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.retainedDyadicGap_le
