module

public import Erdos1160.Order1620RadicalFree
public import Erdos1160.SolvableRadicalChiefFactorRecurrence

import all Erdos1160.OddExtensionFibers
import Mathlib.Data.Fin.VecNotation

/-!
# The nonsolvable classes at order 1620 by radical quotient
-/

@[expose] public section

namespace Erdos1160

/-- Every nonsolvable group of order 1620 has a radical quotient of order
60, 180, or 540. -/
theorem gWith_order1620_nonsolvable_le_radical_quotient_counts :
    gWith (fun G => ¬ Group.IsSolvable G) 1620 ≤
      gWith (HasSolvableRadicalQuotientOrder 60) 1620 +
        gWith (HasSolvableRadicalQuotientOrder 180) 1620 +
        gWith (HasSolvableRadicalQuotientOrder 540) 1620 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop := ![HasSolvableRadicalQuotientOrder 60,
    HasSolvableRadicalQuotientOrder 180, HasSolvableRadicalQuotientOrder 540]
  have h := gWith_le_sum_of_cover (fun G => ¬ Group.IsSolvable G) F 1620 (by
    intro G hG hnon
    let R := solvableRadical G
    have hdiv : Nat.card (G ⧸ R) ∣ 1620 := hG ▸ R.index_eq_card ▸ R.index_dvd_card
    have hcard : 1 < Nat.card (G ⧸ R) := by
      by_contra! h
      let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp h
      exact hnon (Group.isSolvable_of_subgroup_quotient R)
    rcases card_eq_60_or_180_or_540_of_radical_free_dvd_1620 hdiv hcard
      (quotient_solvableRadical_no_solvable_normal_subgroup G) with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  simpa [F, add_assoc] using h

end Erdos1160

/-- info: 'Erdos1160.gWith_order1620_nonsolvable_le_radical_quotient_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1620_nonsolvable_le_radical_quotient_counts
