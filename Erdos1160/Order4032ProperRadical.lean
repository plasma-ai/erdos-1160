module

public import Erdos1160.SolvableRadicalChiefFactorFiniteCount
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import all Erdos1160.Order2016RadicalQuotient
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderThreeHundredThirtySix
import Erdos1160.OrderFiveHundredFourNormalizerCosetBound
import Erdos1160.OrderOneThousandEight
import Erdos1160.Order1344Count
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

/-!
# The order-4032 nonsolvable families with nontrivial solvable radical
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem order4032_proper_quotient_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 4032)
    (hns : ¬ Group.IsSolvable G) (hne : solvableRadical G ≠ ⊥) :
    Nat.card (G ⧸ solvableRadical G) ∈ ({168, 336, 504, 1008, 1344} : Finset ℕ) := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ 4032 := hG ▸ R.card_quotient_dvd_card
  have hlt : Nat.card Q < 4032 := by
    rw [← hG, Subgroup.card_eq_card_quotient_mul_card_subgroup R]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (R.one_lt_card_iff_ne_bot.mpr hne)
  have hn : ¬ Group.IsSolvable Q := by
    intro hh
    let : Group.IsSolvable (G ⧸ R) := hh
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  have test : ∀ d ∈ (4032 : ℕ).divisors, d < 4032 → d ∣ 2016 ∨ d.primeFactors.card ≤ 2 ∨ d = 1344 := by
    decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlt with h | h | h
  · rcases order2016_terminal_order_of_radical_free (G := Q) h hn
        (quotient_solvableRadical_no_solvable_normal_subgroup G) with hh | hh | hh | hh
    all_goals change Nat.card Q ∈ _
    all_goals rw [hh]
    all_goals decide
  · exact (hn (isSolvable_of_primeFactors_card_le_two Q h)).elim
  · change Nat.card Q ∈ _
    rw [h]
    decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem order4032_lift_values :
    refinedRadicalChiefLiftMultiplier 168 5 4032 = 18102028861440 ∧
    refinedRadicalChiefLiftMultiplier 336 4 4032 = 129654325248 ∧
    refinedRadicalChiefLiftMultiplier 504 3 4032 = 137571074048 ∧
    refinedRadicalChiefLiftMultiplier 1008 2 4032 = 1090519040 ∧
    refinedRadicalChiefLiftMultiplier 1344 2 4032 = 192 := by decide +kernel

/-- All nontrivial-radical nonsolvable groups cost less than one percent of the finite allowance. -/
theorem gWith_order4032_nontrivial_radical_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G ∧ solvableRadical G ≠ ⊥) 4032 ≤ 653839236134891776 := by
  let F (i : Fin 5) : FiniteGrp.{0} → Prop :=
    ![HasSolvableRadicalQuotientOrder 168, HasSolvableRadicalQuotientOrder 336,
      HasSolvableRadicalQuotientOrder 504, HasSolvableRadicalQuotientOrder 1008,
      HasSolvableRadicalQuotientOrder 1344] i
  have h := Higman.gWith_le_sum_of_order_cover (n := 4032)
    (P := fun G => ¬ Group.IsSolvable G ∧ solvableRadical G ≠ ⊥) F (by
      rintro G hG ⟨hn, hr⟩
      have hh := order4032_proper_quotient_cover G hG hn hr
      simp only [mem_insert, mem_singleton] at hh
      rcases hh with h | h | h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩)
  obtain ⟨v₁, v₂, v₃, v₄, v₅⟩ := order4032_lift_values
  have a := gWith_radical_quotient_le_of_refined_terminal_cap 168 5 4032 1400 _ (by decide)
    g_one_hundred_sixty_eight_le_1400 (by decide) v₁
  have b := gWith_radical_quotient_le_of_refined_terminal_cap 336 4 4032 93864 _ (by decide)
    g_three_hundred_thirty_six_le_93864 (by decide) v₂
  have c := gWith_radical_quotient_le_of_refined_terminal_cap 504 3 4032 873880 _ (by decide)
    g_five_hundred_four_le_873880 (by decide) v₃
  have d := gWith_radical_quotient_le_of_refined_terminal_cap 1008 2 4032 451524544 _ (by decide)
    g_one_thousand_eight_le (by decide) v₄
  have e := gWith_radical_quotient_le_of_refined_terminal_cap 1344 2 4032 19321873413612 _ (by decide)
    g_order1344_le_19321873413612 (by decide) v₅
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change gWith _ 4032 ≤ gWith (HasSolvableRadicalQuotientOrder 168) 4032 +
    (gWith (HasSolvableRadicalQuotientOrder 336) 4032 +
    (gWith (HasSolvableRadicalQuotientOrder 504) 4032 +
    (gWith (HasSolvableRadicalQuotientOrder 1008) 4032 + gWith (HasSolvableRadicalQuotientOrder 1344) 4032))) at h
  omega

end Erdos1160
