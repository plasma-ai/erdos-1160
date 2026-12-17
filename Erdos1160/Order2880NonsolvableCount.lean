module

public import Erdos1160.Order2880RadicalQuotients
import all Erdos1160.Order1440
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.Order3960NonsolvableReduction
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Order720Count
import Mathlib.Data.Fin.VecNotation

/-! # An upper bound for nonsolvable groups of order 2880 -/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order2880_lift_values :
    refinedRadicalChiefLiftMultiplier 60 6 2880 = 592024857673728 ∧
    refinedRadicalChiefLiftMultiplier 120 5 2880 = 13150904647680 ∧
    refinedRadicalChiefLiftMultiplier 360 3 2880 = 98878619648 ∧
    refinedRadicalChiefLiftMultiplier 720 2 2880 = 788529152 ∧
    refinedRadicalChiefLiftMultiplier 1440 1 2880 = 32768 := by decide +kernel

/-- There are at most 646,842,111,371,968,512 nonsolvable classes at order 2880. -/
theorem gWith_order2880_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 2880 ≤ 646842111371968512 := by
  let F : Fin 5 → FiniteGrp.{0} → Prop := ![HasSolvableRadicalQuotientOrder 60,
    HasSolvableRadicalQuotientOrder 120, HasSolvableRadicalQuotientOrder 360,
    HasSolvableRadicalQuotientOrder 720, HasSolvableRadicalQuotientOrder 1440]
  have h := gWith_le_sum_of_cover (fun G => ¬ Group.IsSolvable G) F 2880 (by
    intro G hG hn
    rcases order2880_radical_quotient_cover G hG hn with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change _ ≤ gWith (HasSolvableRadicalQuotientOrder 60) 2880 +
    (gWith (HasSolvableRadicalQuotientOrder 120) 2880 +
    (gWith (HasSolvableRadicalQuotientOrder 360) 2880 +
    (gWith (HasSolvableRadicalQuotientOrder 720) 2880 +
     gWith (HasSolvableRadicalQuotientOrder 1440) 2880))) at h
  have aux {d f B M : ℕ} (hB : gWith (fun G => solvableRadical G = ⊥) d ≤ B)
      (hdf : 2880 ≤ 2 ^ f * d) (hM : refinedRadicalChiefLiftMultiplier d f 2880 = M) :
      gWith (HasSolvableRadicalQuotientOrder d) 2880 ≤ B * M := by
    have hh := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
      d f 2880 (refined_radical_chief_factor_bounds _) (by decide) hdf
    rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount d f 2880 = M from hM,
      gWith_radical_quotient_order_self] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hB)
  have h1440 : gWith (fun G => solvableRadical G = ⊥) 1440 ≤ 78422400 :=
    (Higman.gWith_le_of_order_cover order1440_radical_free_degree_ten_chart).trans
      gWith_order1440_degree_ten_chart_le
  obtain ⟨v60, v120, v360, v720, v1440⟩ := order2880_lift_values
  have h720 := gWith_radical_quotient_le_of_refined_terminal_cap 720 2 2880 787944177 788529152
    (by decide) g_order720_le (by decide) v720
  exact h.trans (Nat.add_le_add (aux gWith_order_sixty_radical_free_le_one (by decide) v60)
    (Nat.add_le_add (aux gWith_order_one_hundred_twenty_radical_free_le_one (by decide) v120)
    (Nat.add_le_add (aux gWith_radical_free_360_le (by decide) v360)
    (Nat.add_le_add h720 (aux h1440 (by decide) v1440)))))

end Erdos1160

/-- info: 'Erdos1160.gWith_order2880_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order2880_nonsolvable_le
