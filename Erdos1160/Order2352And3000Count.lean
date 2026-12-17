module

public import Erdos1160.Order2352And3000RadicalQuotients
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts
import all Erdos1160.OddExtensionFibers
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderThreeHundredThirtySix
import Mathlib.Data.Fin.VecNotation

/-!
# Counting groups of orders 2352 and 3000 by their solvable radicals
-/

@[expose] public section

namespace Erdos1160

private theorem nonsolvable_count_le_two_terminals {n d e : ℕ}
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = n → ¬ Group.IsSolvable G →
      HasSolvableRadicalQuotientOrder d G ∨ HasSolvableRadicalQuotientOrder e G) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith (HasSolvableRadicalQuotientOrder d) n +
      gWith (HasSolvableRadicalQuotientOrder e) n := by
  let P (i : Fin 2) : FiniteGrp.{0} → Prop :=
    ![HasSolvableRadicalQuotientOrder d, HasSolvableRadicalQuotientOrder e] i
  have h := gWith_le_sum_of_cover (fun G => ¬ Group.IsSolvable G) P n (by
    intro G hG hns
    rcases hcover G hG hns with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩)
  rw [Fin.sum_univ_two] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem radical_lift_values :
    refinedRadicalChiefLiftMultiplier 168 4 2352 = 225792 ∧
    refinedRadicalChiefLiftMultiplier 336 3 2352 = 2352 ∧
    refinedRadicalChiefLiftMultiplier 60 6 3000 = 630036000 ∧
    refinedRadicalChiefLiftMultiplier 120 5 3000 = 45003000 := by
  decide +kernel

/-- The two terminal orders give at most 536,876,928 nonsolvable classes of order 2352. -/
theorem gWith_order2352_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 2352 ≤ 536876928 := by
  have h₁ := gWith_radical_quotient_le_of_refined_terminal_cap 168 4 2352 1400 225792
    (by decide) g_one_hundred_sixty_eight_le_1400 (by decide) radical_lift_values.1
  have h₂ := gWith_radical_quotient_le_of_refined_terminal_cap 336 3 2352 93864 2352
    (by decide) g_three_hundred_thirty_six_le_93864 (by decide) radical_lift_values.2.1
  exact (nonsolvable_count_le_two_terminals order2352_radical_quotient_cover).trans
    (Nat.add_le_add h₁ h₂)

/-- The two radical-free terminal types give at most 675,039,000 nonsolvable classes of order 3000. -/
theorem gWith_order3000_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 3000 ≤ 675039000 := by
  have aux {d f M : ℕ} (hB : gWith (fun G => solvableRadical G = ⊥) d ≤ 1)
      (hdf : 3000 ≤ 2 ^ f * d) (hM : refinedRadicalChiefLiftMultiplier d f 3000 = M) :
      gWith (HasSolvableRadicalQuotientOrder d) 3000 ≤ M := by
    have h := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
      d f 3000 (refined_radical_chief_factor_bounds _) (by decide) hdf
    rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount d f 3000 = M from hM,
      gWith_radical_quotient_order_self] at h
    exact h.trans ((Nat.mul_le_mul_right _ hB).trans_eq (one_mul M))
  exact (nonsolvable_count_le_two_terminals order3000_radical_quotient_cover).trans
    (Nat.add_le_add (aux gWith_order_sixty_radical_free_le_one (by decide) radical_lift_values.2.2.1)
      (aux gWith_order_one_hundred_twenty_radical_free_le_one (by decide) radical_lift_values.2.2.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem solvable_values :
    solvableChiefCountTable refinedChiefActionCount 12 2352 = 49162977043 ∧
    solvableChiefCountTable refinedChiefActionCount 12 3000 = 1925953743722 := by
  decide +kernel

/-- There are at most 49,699,853,971 groups of order 2352 up to isomorphism. -/
theorem g_order2352_le : g 2352 ≤ 49699853971 := by
  rw [g_eq_solvable_add_nonsolvable]
  have hs := gWith_solvable_le_chief_count_table refinedChiefActionCount
    gWith_solvable_le_sum_refined_chief_factors 12 2352 (by decide) (by decide)
  exact Nat.add_le_add (hs.trans_eq solvable_values.1) gWith_order2352_nonsolvable_le

/-- There are at most 1,926,628,782,722 groups of order 3000 up to isomorphism. -/
theorem g_order3000_le : g 3000 ≤ 1926628782722 := by
  rw [g_eq_solvable_add_nonsolvable]
  have hs := gWith_solvable_le_chief_count_table refinedChiefActionCount
    gWith_solvable_le_sum_refined_chief_factors 12 3000 (by decide) (by decide)
  exact Nat.add_le_add (hs.trans_eq solvable_values.2) gWith_order3000_nonsolvable_le

end Erdos1160

/--
info: 'Erdos1160.gWith_order2352_nonsolvable_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order2352_nonsolvable_le

/--
info: 'Erdos1160.gWith_order3000_nonsolvable_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3000_nonsolvable_le

/--
info: 'Erdos1160.g_order2352_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2352_le

/--
info: 'Erdos1160.g_order3000_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order3000_le
