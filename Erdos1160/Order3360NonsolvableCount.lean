module

public import Erdos1160.Order3360RadicalFree
public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.OddExtensionFibers
import Erdos1160.Order672Count
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderThreeHundredThirtySix
import Mathlib.Data.Fin.VecNotation

/-! # Nonsolvable classes at order 3360 -/

@[expose] public section

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order3360_lift_multipliers :
    refinedRadicalChiefLiftMultiplier 60 6 3360 = 11824128000 ∧
    refinedRadicalChiefLiftMultiplier 120 5 3360 = 703856640 ∧
    refinedRadicalChiefLiftMultiplier 168 5 3360 = 1117519872 ∧
    refinedRadicalChiefLiftMultiplier 336 4 3360 = 1032192 ∧
    refinedRadicalChiefLiftMultiplier 672 3 3360 = 672 := by decide +kernel

/-- At most 2,348,752,456,704 nonsolvable isomorphism classes have order 3360. -/
theorem gWith_order3360_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 3360 ≤ 2348752456704 := by
  let F : Fin 5 → FiniteGrp.{0} → Prop := ![HasSolvableRadicalQuotientOrder 60,
    HasSolvableRadicalQuotientOrder 120, HasSolvableRadicalQuotientOrder 168,
    HasSolvableRadicalQuotientOrder 336, HasSolvableRadicalQuotientOrder 672]
  have h := gWith_le_sum_of_cover (fun G => ¬ Group.IsSolvable G) F 3360 (by
    intro G hG hn
    let R := solvableRadical G
    have hd : Nat.card (G ⧸ R) ∣ 3360 := hG ▸ R.card_quotient_dvd_card
    have hp : 1 < Nat.card (G ⧸ R) := by
      by_contra! hh
      let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
      exact hn (Group.isSolvable_of_subgroup_quotient R)
    have hb : solvableRadical (G ⧸ R) = ⊥ :=
      quotient_solvableRadical_no_solvable_normal_subgroup G _ inferInstance inferInstance
    have he := order3360_radical_free_terminal_orders (FiniteGrp.of (G ⧸ R)) hd hp hb
    change Nat.card (G ⧸ R) ∈ ({60, 120, 168, 336, 672} : Finset ℕ) at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩)
  have hs : gWith (fun G => ¬ Group.IsSolvable G) 3360 ≤
      gWith (HasSolvableRadicalQuotientOrder 60) 3360 + gWith (HasSolvableRadicalQuotientOrder 120) 3360 +
      gWith (HasSolvableRadicalQuotientOrder 168) 3360 + gWith (HasSolvableRadicalQuotientOrder 336) 3360 +
      gWith (HasSolvableRadicalQuotientOrder 672) 3360 := by
    simpa [F, Fin.sum_univ_succ, add_assoc] using h
  have aux {d f M : ℕ} (hB : gWith (fun G => solvableRadical G = ⊥) d ≤ 1)
      (hdf : 3360 ≤ 2 ^ f * d) (hM : refinedRadicalChiefLiftMultiplier d f 3360 = M) :
      gWith (HasSolvableRadicalQuotientOrder d) 3360 ≤ M := by
    have h := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
      d f 3360 (refined_radical_chief_factor_bounds _) (by decide) hdf
    rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount d f 3360 = M from hM,
      gWith_radical_quotient_order_self] at h
    exact h.trans ((Nat.mul_le_mul_right _ hB).trans_eq (one_mul M))
  obtain ⟨hm₁, hm₂, hm₃, hm₄, hm₅⟩ := order3360_lift_multipliers
  have h₁ := aux gWith_order_sixty_radical_free_le_one (by decide) hm₁
  have h₂ := aux gWith_order_one_hundred_twenty_radical_free_le_one (by decide) hm₂
  have h₃ := gWith_radical_quotient_le_of_refined_terminal_cap 168 5 3360 1400 1117519872
    (by decide) g_one_hundred_sixty_eight_le_1400 (by decide) hm₃
  have h₄ := gWith_radical_quotient_le_of_refined_terminal_cap 336 4 3360 93864 1032192
    (by decide) g_three_hundred_thirty_six_le_93864 (by decide) hm₄
  have h₅ := gWith_radical_quotient_le_of_refined_terminal_cap 672 3 3360 1004183008 672
    (by decide) g_order672_le (by decide) hm₅
  omega

end Erdos1160
