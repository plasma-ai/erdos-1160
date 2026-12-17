module

public import Erdos1160.SolvableRadicalChiefFactorRecurrence
public import Erdos1160.Order3120SimpleDivisors
import Erdos1160.SingleSimpleSixtyRadicalFree
import all Erdos1160.Order1680RadicalDivisors
import all Erdos1160.Order1680NonsolvableCount
import all Erdos1160.Order2352And3000Count
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount

/-!
# The radical quotient count at order 3120
-/

@[expose] public section

namespace Erdos1160

private theorem order3120_radical_quotient_cover
    (hno : ∀ H : FiniteGrp.{0}, Nat.card H = 3120 → ¬ Group.IsSolvable H → ¬ IsSimpleGroup H)
    (G : FiniteGrp.{0}) (hG : Nat.card G = 3120) (hn : ¬ Group.IsSolvable G) :
    HasSolvableRadicalQuotientOrder 60 G ∨ HasSolvableRadicalQuotientOrder 120 G := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hd : Nat.card Q ∣ 3120 := hG ▸ R.card_quotient_dvd_card
  have hpos : 1 < Nat.card Q := by
    by_contra! hh
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
    exact hn (Group.isSolvable_of_subgroup_quotient R)
  have hbot : solvableRadical Q = ⊥ := by
    change solvableRadical (G ⧸ solvableRadical G) = ⊥
    exact quotient_solvableRadical_no_solvable_normal_subgroup G _ (solvableRadical_normal _) (solvableRadical_isSolvable _)
  obtain ⟨_, h720⟩ := sixty_dvd_and_card_dvd_720_of_simple_divisors Q hd (by decide) (by decide)
    (fun H hs hn hd => @card_sixty_of_simple_proper_dvd_3120 H hs hn hd (fun he => hno H he hn hs)) hbot hpos
  exact order1680_card_eq_sixty_or_one_twenty_of_dvd_240 Q (Nat.dvd_gcd hd h720) hpos
    (fun N hn hs => le_bot_iff.mp (hbot ▸ @le_solvableRadical Q _ _ N hn hs))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem lift_values : refinedRadicalChiefLiftMultiplier 60 6 3120 = 4131840 ∧
    refinedRadicalChiefLiftMultiplier 120 5 3120 = 23040 := by decide +kernel

/-- Proper radical quotients of orders sixty and 120 give the full bound once
nonsolvable simple groups of order 3120 are excluded. -/
theorem gWith_order3120_nonsolvable_le_of_no_simple
    (hno : ∀ H : FiniteGrp.{0}, Nat.card H = 3120 → ¬ Group.IsSolvable H → ¬ IsSimpleGroup H) :
    gWith (fun G => ¬ Group.IsSolvable G) 3120 ≤ 4154880 := by
  have aux {d f M : ℕ} (hB : gWith (fun G => solvableRadical G = ⊥) d ≤ 1)
      (hdf : 3120 ≤ 2 ^ f * d) (hM : refinedRadicalChiefLiftMultiplier d f 3120 = M) :
      gWith (HasSolvableRadicalQuotientOrder d) 3120 ≤ M := by
    have h := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount d f 3120
      (refined_radical_chief_factor_bounds _) (by decide) hdf
    rw [show radicalChiefLiftMultiplier refinedRadicalChiefActionCount d f 3120 = M from hM,
      gWith_radical_quotient_order_self] at h
    exact h.trans ((Nat.mul_le_mul_right _ hB).trans_eq (one_mul M))
  exact (nonsolvable_count_le_two_terminals (order3120_radical_quotient_cover hno)).trans
    (Nat.add_le_add (aux gWith_order_sixty_radical_free_le_one (by decide) lift_values.1)
      (aux gWith_order_one_hundred_twenty_radical_free_le_one (by decide) lift_values.2))

end Erdos1160
