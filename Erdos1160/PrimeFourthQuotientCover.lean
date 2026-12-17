module

public import Erdos1160.OddHallQuotientCover
public import Erdos1160.PrimeFourthAutRank
import Erdos1160.PrimeGroupCode

/-!
# Quotient representatives at odd part a fourth power
-/

public section

namespace Erdos1160

/-- Fixed binary exponent representatives for a self-centralizing normal
Hall subgroup of order `p^4`. -/
noncomputable def primeFourthQuotientCover (p u : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    OddHallQuotientCover (p ^ 4) u 6 (8 * (p - 1) ^ 4) :=
  oddHallQuotientCoverOfSylowBounds (p ^ 4) u 6 (8 * (p - 1) ^ 4)
    ((Fact.out : p.Prime).odd_of_ne_two (by omega)).pow
    (fun _ hA S => card_sylow_two_mulAut_prime_fourth_le hp5 hA S)
    (fun _ hA S L => rank_subgroup_sylow_two_mulAut_odd_prime_fourth_le_six (by omega) hA S L)

/-- The triangular presentation count and the six generator choices
give a polynomial bound on the number of representatives. -/
theorem card_primeFourthQuotientCover_index_le (p u : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    Nat.card (primeFourthQuotientCover p u hp5).Index ≤ p ^ 10 * (8 * (p - 1) ^ 4) ^ 6 := by
  have hcount : g (p ^ 4) ≤ p ^ 10 := by
    simpa only [show (4 + 1 : ℕ).choose 3 = 10 by decide] using
      (PrimePresentation.g_prime_pow_le (p := p) (n := 4))
  exact (primeFourthQuotientCover p u hp5).card_index_le.trans (Nat.mul_le_mul_right _ hcount)

end Erdos1160

/-- info: 'Erdos1160.primeFourthQuotientCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.primeFourthQuotientCover

/-- info: 'Erdos1160.card_primeFourthQuotientCover_index_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_primeFourthQuotientCover_index_le
