module

public import Erdos1160.SolvableRadicalChiefFactorRecurrence
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.SingleSimpleSixtyRadicalFree
import all Erdos1160.Order1680RadicalDivisors
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.Order2352And3000Count
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount

/-!
# Nonsolvable groups of order 2400

The quotient by the solvable radical has order 60 or 120. Each order
contributes one possible terminal class to the chief factor recurrence.
-/

@[expose] public section

namespace Erdos1160

theorem order2400_radical_quotient_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 2400)
    (hns : ¬ Group.IsSolvable G) :
    HasSolvableRadicalQuotientOrder 60 G ∨ HasSolvableRadicalQuotientOrder 120 G := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ 2400 := hG ▸ R.card_quotient_dvd_card
  have hpos : 1 < Nat.card Q := by
    by_contra! hh
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  have hrad : ∀ N : Subgroup Q, N.Normal → Group.IsSolvable N → N = ⊥ :=
    quotient_solvableRadical_no_solvable_normal_subgroup G
  have hbot : solvableRadical Q = ⊥ := hrad _
    (solvableRadical_normal (G ⧸ solvableRadical G)) (solvableRadical_isSolvable (G ⧸ solvableRadical G))
  obtain ⟨_, h720⟩ := sixty_dvd_and_card_dvd_720_of_simple_divisors Q hd (by decide) (by decide)
    (fun H hs hn hdiv => @card_eq_sixty_of_simple_dvd_2400 H hs hn hdiv) hbot hpos
  have h240 : Nat.card Q ∣ 240 := Nat.dvd_gcd hd h720
  exact order1680_card_eq_sixty_or_one_twenty_of_dvd_240 Q h240 hpos hrad

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order2400_lift_values :
    refinedRadicalChiefLiftMultiplier 60 6 2400 = 49665024000 ∧
    refinedRadicalChiefLiftMultiplier 120 5 2400 = 2929459200 := by decide +kernel

/-- At most 52,594,483,200 nonsolvable isomorphism classes have order 2400. -/
theorem gWith_order2400_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 2400 ≤ 52594483200 := by
  have aux {d f M : ℕ} (hB : gWith (fun G => solvableRadical G = ⊥) d ≤ 1)
      (hdf : 2400 ≤ 2 ^ f * d) (hM : refinedRadicalChiefLiftMultiplier d f 2400 = M) :
      gWith (HasSolvableRadicalQuotientOrder d) 2400 ≤ M := by
    have h := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
      d f 2400 (refined_radical_chief_factor_bounds _) (by decide) hdf
    rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount d f 2400 = M from hM,
      gWith_radical_quotient_order_self] at h
    exact h.trans ((Nat.mul_le_mul_right _ hB).trans_eq (one_mul M))
  exact (nonsolvable_count_le_two_terminals order2400_radical_quotient_cover).trans
    (Nat.add_le_add (aux gWith_order_sixty_radical_free_le_one (by decide) order2400_lift_values.1)
      (aux gWith_order_one_hundred_twenty_radical_free_le_one (by decide) order2400_lift_values.2))

end Erdos1160
