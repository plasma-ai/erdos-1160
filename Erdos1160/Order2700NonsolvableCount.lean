module

public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import Erdos1160.Order2700SimpleDivisors
import Erdos1160.SingleSimpleSixtyRadicalFree
import all Erdos1160.Order1260SolvableNormal
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount

/-!
# Nonsolvable groups of order 2700

Their quotient by the solvable radical has order sixty. The refined chief
factor recurrence counts the lifts through a radical of order forty-five.
-/

@[expose] public section

namespace Erdos1160

/-- A group of order 180 has a nontrivial solvable normal subgroup. -/
private theorem radical_ne_bot_of_card_180 (G : FiniteGrp.{0}) (hG : Nat.card G = 180) :
    solvableRadical G ≠ ⊥ := by
  intro h
  obtain ⟨N, hn, hb, hs⟩ := exists_nontrivial_solvable_normal_of_normal_180 G ⊤
    (Subgroup.card_top.trans hG)
  exact hb (le_bot_iff.mp (h ▸ @le_solvableRadical G _ _ N hn hs))

/-- Every nonsolvable group of order 2700 has radical quotient of order sixty. -/
theorem order2700_radical_quotient_sixty (G : FiniteGrp.{0}) (hG : Nat.card G = 2700)
    (hns : ¬ Group.IsSolvable G) : HasSolvableRadicalQuotientOrder 60 G := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ 2700 := hG ▸ R.card_quotient_dvd_card
  have hpos : 1 < Nat.card Q := by
    by_contra! hh
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  have hbot : solvableRadical Q = ⊥ :=
    quotient_solvableRadical_no_solvable_normal_subgroup G _
      (solvableRadical_normal (G ⧸ solvableRadical G))
      (solvableRadical_isSolvable (G ⧸ solvableRadical G))
  obtain ⟨h60, h720⟩ := sixty_dvd_and_card_dvd_720_of_simple_divisors Q hd (by decide)
    (by decide) (fun H hsimple hn hdiv => @card_eq_sixty_of_simple_dvd_2700 H hsimple hn hdiv)
    hbot hpos
  have h180 : Nat.card Q ∣ 180 := Nat.dvd_gcd hd h720
  have hcases : ∀ d ∈ (180 : ℕ).divisors, 60 ∣ d → d = 60 ∨ d = 180 := by decide +kernel
  exact (hcases _ (Nat.mem_divisors.mpr ⟨h180, by decide⟩) h60).resolve_right
    (fun he => radical_ne_bot_of_card_180 Q he hbot)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order2700_lift_multiplier : refinedRadicalChiefLiftMultiplier 60 6 2700 = 7322400 := by
  decide +kernel

/-- At most 7,322,400 nonsolvable isomorphism classes have order 2700. -/
theorem gWith_order2700_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 2700 ≤ 7322400 := by
  have hcover : classesWith (fun G => ¬ Group.IsSolvable G) 2700 ⊆
      classesWith (HasSolvableRadicalQuotientOrder 60) 2700 := by
    rintro _ ⟨G, ⟨hG, hn⟩, rfl⟩
    exact ⟨G, ⟨hG, order2700_radical_quotient_sixty G hG hn⟩, rfl⟩
  have hlift := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
    60 6 2700 (refined_radical_chief_factor_bounds _) (by decide) (by decide)
  rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount 60 6 2700 = 7322400
      from order2700_lift_multiplier, gWith_radical_quotient_order_self] at hlift
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hlift.trans ((Nat.mul_le_mul_right _ gWith_order_sixty_radical_free_le_one).trans_eq (one_mul _)))

end Erdos1160
