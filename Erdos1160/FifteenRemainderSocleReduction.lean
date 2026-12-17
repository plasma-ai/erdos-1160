module

public import Erdos1160.FifteenCandidateSocleReduction

/-! # The weighted contribution from two-factor socles at the exponent-fifteen support -/

public section

open Finset Erdos1160.SeedFourteen Erdos1160.SeedFifteen
namespace Erdos1160.FiniteRange

theorem weighted_two_socle_charge_le {S : Finset ℕ} (hS : S ⊆ fifteenCandidates)
    (w : ℕ → ℕ) (hw : ∀ n ∈ twoSocleOrders, w n ≤ 2) :
    (∑ n ∈ S, w n * twoSocleRowCharge n) ≤ 38850783851675036001960 := by
  have hc (n : ℕ) (hn : n ∈ S) : w n * twoSocleRowCharge n ≤ 2 * twoSocleRowCharge n := by
    by_cases hm : n ∈ twoSocleOrders
    · exact Nat.mul_le_mul_right _ (hw n hm)
    · have hb := candidate_interval (hS hn)
      rw [← twoSocleLiftCharge_eq_row hb.1 hb.2.1.le,twoSocleLiftCharge_eq_zero hb.1 hb.2.1.le hm]
      simp only [mul_zero,le_refl]
  calc
    _ ≤ ∑ n ∈ S, 2 * twoSocleRowCharge n := sum_le_sum hc
    _ = 2 * ∑ n ∈ S, twoSocleRowCharge n := (mul_sum ..).symm
    _ ≤ 2 * ∑ n ∈ fifteenCandidates, twoSocleRowCharge n :=
      Nat.mul_le_mul_left _ (sum_le_sum_of_subset hS)
    _ = _ := congrArg (2 * ·) fifteenCandidates_two_socle_charge

/-- This includes an arbitrary affordable-row mask and the extra midpoint weight. -/
theorem weighted_nonsolvable_le_single_socle {S : Finset ℕ} (hS : S ⊆ fifteenCandidates)
    (w : ℕ → ℕ) (hw : ∀ n ∈ twoSocleOrders, w n ≤ 2) :
    (∑ n ∈ S, w n * gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      (∑ n ∈ S, w n * gWith HasSimpleRadicalSocle n) + 38850783851675036001960 := by
  have h (n : ℕ) (hn : n ∈ S) := Nat.mul_le_mul_left (w n)
    (nonsolvable_le_single_socle_add_row (candidate_interval (hS hn)).1 (candidate_interval (hS hn)).2.1.le)
  calc
    _ ≤ ∑ n ∈ S, w n * (gWith HasSimpleRadicalSocle n + twoSocleRowCharge n) := sum_le_sum h
    _ = (∑ n ∈ S, w n * gWith HasSimpleRadicalSocle n) + ∑ n ∈ S, w n * twoSocleRowCharge n := by
      simp only [Nat.mul_add,sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left (weighted_two_socle_charge_le hS w hw) _

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.weighted_nonsolvable_le_single_socle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.weighted_nonsolvable_le_single_socle
