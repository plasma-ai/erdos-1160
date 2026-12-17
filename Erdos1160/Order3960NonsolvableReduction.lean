module

public import Erdos1160.Order3960RadicalQuotients
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Order1320FaithfulCount
import Erdos1160.OrderThreeHundredSixtyAlternatingCount
import Erdos1160.OrderThreeHundredSixtyRadicalFree
import all Erdos1160.Order3300NonsolvableCount
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount
import Mathlib.Data.Fin.VecNotation

/-!
# Bounding the nonsimple contribution at order 3960
-/

@[expose] public section

namespace Erdos1160

private theorem gWith_radical_free_360_le :
    gWith (fun G => solvableRadical G = ⊥) 360 ≤ 252000 := by
  refine (?_ : _ ≤ gWith (fun G => IsSimpleGroup G) 360).trans order_three_hundred_sixty_simple_classes_le_252000
  apply Higman.gWith_le_of_order_cover
  intro G hG hR
  rcases order_three_hundred_sixty_simple_or_normal_solvable hG with h | ⟨N, hn, hne, hs⟩
  · exact h
  · exact (hne (le_bot_iff.mp (hR ▸ @le_solvableRadical G _ _ N hn hs))).elim

private theorem gWith_radical_free_1320_le :
    gWith (fun G => solvableRadical G = ⊥) 1320 ≤ 479001600 := by
  refine (?_ : _ ≤ gWith Order1320FaithfulSylowEleven 1320).trans order1320_faithful_classes_le
  apply Higman.gWith_le_of_order_cover
  intro G hG hR
  have hn {p : ℕ} (hp : p.Prime) : ¬ HasNormalPrime p G := by
    rintro ⟨N, hnormal, hc⟩
    let : Fact p.Prime := ⟨hp⟩
    let : IsCyclic N := isCyclic_of_prime_card hc
    have hb : N = ⊥ := le_bot_iff.mp (hR ▸ @le_solvableRadical G _ _ N hnormal inferInstance)
    exact hp.ne_one (hc.symm.trans (hb ▸ Subgroup.card_bot))
  exact (((order1320_sylow_eleven_cover G hG).resolve_left (hn (by decide))).resolve_left
    (hn (by decide))).resolve_left (hn (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lift_values :
    refinedRadicalChiefLiftMultiplier 60 7 3960 = 161280 ∧
    refinedRadicalChiefLiftMultiplier 120 6 3960 = 11520 ∧
    refinedRadicalChiefLiftMultiplier 360 4 3960 = 360 ∧
    refinedRadicalChiefLiftMultiplier 660 3 3960 = 288 ∧
    refinedRadicalChiefLiftMultiplier 1320 2 3960 = 24 := by
  decide +kernel

/-- Removing the five proper radical quotients leaves only nonsolvable simple groups. -/
theorem gWith_order3960_nonsolvable_le_simple_add :
    gWith (fun G => ¬ Group.IsSolvable G) 3960 ≤
      gWith (fun G => ¬ Group.IsSolvable G ∧ IsSimpleGroup G) 3960 + 11586954240 := by
  let P : Fin 6 → FiniteGrp.{0} → Prop := ![fun G => ¬ Group.IsSolvable G ∧ IsSimpleGroup G,
    HasSolvableRadicalQuotientOrder 60, HasSolvableRadicalQuotientOrder 120,
    HasSolvableRadicalQuotientOrder 360, HasSolvableRadicalQuotientOrder 660,
    HasSolvableRadicalQuotientOrder 1320]
  have h := gWith_le_sum_of_cover (fun G => ¬ Group.IsSolvable G) P 3960 (by
    intro G hG hn
    let R := solvableRadical G
    let Q := FiniteGrp.of (G ⧸ R)
    have hd : Nat.card Q ∣ 3960 := hG ▸ R.card_quotient_dvd_card
    have hpos : 1 < Nat.card Q := by
      by_contra! hh
      let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
      exact hn (Group.isSolvable_of_subgroup_quotient R)
    have hrad : solvableRadical Q = ⊥ :=
      quotient_solvableRadical_no_solvable_normal_subgroup G _
        (solvableRadical_normal (G ⧸ R)) (solvableRadical_isSolvable (G ⧸ R))
    rcases order3960_radical_free_cases Q hd hrad hpos with hsmall | ⟨hq, hS⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
      rcases hsmall with h | h | h | h | h
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
      · exact ⟨4, h⟩
      · exact ⟨5, h⟩
    · change Nat.card (G ⧸ R) = 3960 at hq
      have hm := R.card_eq_card_quotient_mul_card_subgroup
      rw [hG, hq] at hm
      have hb : R = ⊥ := R.eq_bot_of_card_eq (by omega)
      let : IsSimpleGroup Q := hS
      let e : Q ≃* G := (QuotientGroup.quotientMulEquivOfEq hb).trans QuotientGroup.quotientBot
      exact ⟨0, hn, e.symm.isSimpleGroup⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  change _ ≤ gWith (fun G => ¬ Group.IsSolvable G ∧ IsSimpleGroup G) 3960 +
    (gWith (HasSolvableRadicalQuotientOrder 60) 3960 + (gWith (HasSolvableRadicalQuotientOrder 120) 3960 +
    (gWith (HasSolvableRadicalQuotientOrder 360) 3960 + (gWith (HasSolvableRadicalQuotientOrder 660) 3960 +
     gWith (HasSolvableRadicalQuotientOrder 1320) 3960)))) at h
  have aux {d f B M : ℕ} (hB : gWith (fun G => solvableRadical G = ⊥) d ≤ B)
      (hdf : 3960 ≤ 2 ^ f * d) (hM : refinedRadicalChiefLiftMultiplier d f 3960 = M) :
      gWith (HasSolvableRadicalQuotientOrder d) 3960 ≤ B * M := by
    have hh := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
      d f 3960 (refined_radical_chief_factor_bounds _) (by decide) hdf
    rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount d f 3960 = M from hM,
      gWith_radical_quotient_order_self] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hB)
  obtain ⟨v60, v120, v360, v660, v1320⟩ := lift_values
  exact h.trans (Nat.add_le_add_left (Nat.add_le_add
    (aux gWith_order_sixty_radical_free_le_one (by decide) v60) (Nat.add_le_add
    (aux gWith_order_one_hundred_twenty_radical_free_le_one (by decide) v120) (Nat.add_le_add
    (aux gWith_radical_free_360_le (by decide) v360) (Nat.add_le_add
    (aux gWith_radical_free_660_le (by decide) v660)
    (aux gWith_radical_free_1320_le (by decide) v1320))))) _)

end Erdos1160
