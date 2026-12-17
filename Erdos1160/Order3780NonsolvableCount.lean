module

public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import Erdos1160.Order3780SimpleDivisors
import Erdos1160.SingleSimpleSixtyRadicalFree
import all Erdos1160.Order1260SolvableNormal
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount

/-!
# Nonsolvable groups of order 3780

Their quotient by the solvable radical has order sixty. The refined chief
factor recurrence counts the lifts through a radical of order sixty-three.
-/

@[expose] public section

namespace Erdos1160

/-- Every nonsolvable group of order 3780 has radical quotient of order sixty. -/
theorem order3780_radical_quotient_sixty (G : FiniteGrp.{0}) (hG : Nat.card G = 3780)
    (hns : ¬ Group.IsSolvable G) : HasSolvableRadicalQuotientOrder 60 G := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ 3780 := hG ▸ R.card_quotient_dvd_card
  have hpos : 1 < Nat.card Q := by
    by_contra! hh
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  have hbot : solvableRadical Q = ⊥ :=
    quotient_solvableRadical_no_solvable_normal_subgroup G _
      (solvableRadical_normal (G ⧸ solvableRadical G))
      (solvableRadical_isSolvable (G ⧸ solvableRadical G))
  obtain ⟨h60, h720⟩ := sixty_dvd_and_card_dvd_720_of_sq_not_dvd Q hd (by decide)
    (fun H hsimple hn hdiv => @card_eq_sixty_of_simple_dvd_3780 H hsimple hn hdiv)
    hbot hpos
  have h180 : Nat.card Q ∣ 180 := Nat.dvd_gcd hd h720
  have hcases : ∀ d ∈ (180 : ℕ).divisors, 60 ∣ d → d = 60 ∨ d = 180 := by decide +kernel
  apply (hcases _ (Nat.mem_divisors.mpr ⟨h180, by decide⟩) h60).resolve_right
  intro he
  obtain ⟨N, hn, hb, hs⟩ := exists_nontrivial_solvable_normal_of_normal_180 Q ⊤
    (Subgroup.card_top.trans he)
  exact hb (le_bot_iff.mp (hbot ▸ @le_solvableRadical Q _ _ N hn hs))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order3780_lift_multiplier : refinedRadicalChiefLiftMultiplier 60 6 3780 = 1529280 := by
  decide +kernel

/-- At most 1,529,280 nonsolvable isomorphism classes have order 3780. -/
theorem gWith_order3780_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 3780 ≤ 1529280 := by
  have hcover : classesWith (fun G => ¬ Group.IsSolvable G) 3780 ⊆
      classesWith (HasSolvableRadicalQuotientOrder 60) 3780 := by
    rintro _ ⟨G, ⟨hG, hn⟩, rfl⟩
    exact ⟨G, ⟨hG, order3780_radical_quotient_sixty G hG hn⟩, rfl⟩
  have hlift := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
    60 6 3780 (refined_radical_chief_factor_bounds _) (by decide) (by decide)
  rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount 60 6 3780 = 1529280
      from order3780_lift_multiplier, gWith_radical_quotient_order_self] at hlift
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hlift.trans ((Nat.mul_le_mul_right _ gWith_order_sixty_radical_free_le_one).trans_eq (one_mul _)))

end Erdos1160

/-- info: 'Erdos1160.gWith_order3780_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3780_nonsolvable_le
