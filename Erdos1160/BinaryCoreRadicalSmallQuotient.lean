module

public import Erdos1160.BinaryCoreRadicalReduction
public import Erdos1160.BinaryHeavySmallCoreTail

import Erdos1160.SolvableOddCoreQuotient

/-!
# The small binary-core class from a radical quotient estimate
-/

@[expose] public section

namespace Erdos1160

local instance binaryCoreRadicalSmallQuotientPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- An order estimate on the radical quotient of the binary-core quotient
places the original group in the bounded binary-core class. -/
theorem hasSmallBinaryCoreQuotientAt_of_radical_quotient {G : FiniteGrp.{0}}
    {n : ℕ} (hn : 0 < n) (hG : Nat.card G = n) (T : Sylow 2 G)
    (hR : BinaryPartAtMostOddSquare
      (Nat.card ((G ⧸ T.normalCore) ⧸ solvableRadical (G ⧸ T.normalCore)))) :
    HasSmallBinaryCoreQuotientAt n G := by
  let Q := G ⧸ T.normalCore
  have hcore (P : Sylow 2 Q) : P.normalCore = ⊥ :=
    @normal_pgroup_eq_bot_sylowCore_quotient G _ 2 _ T P.normalCore
      P.toSubgroup.normalCore_normal (P.isPGroup'.to_le P.normalCore_le)
  have h := (binaryPartAtMostOddSquare_of_radical_quotient hcore hR).factorization_le_two_log2_oddPart_add_one
  have hq := odd_oddPart hn.ne'
  have hcard : Nat.card G = 2 ^ n.factorization 2 * oddPart n :=
    hG.trans (two_pow_mul_oddPart n).symm
  obtain ⟨u, _, hQ, _⟩ := exists_card_sylow_core_quotient T hcard hq.not_two_dvd_nat
  have ho : oddPart (Nat.card Q) = oddPart n := by
    change oddPart (Nat.card (G ⧸ T.normalCore)) = oddPart n
    rw [hQ]
    exact Nat.ordCompl_pow_mul_of_not_dvd u Nat.prime_two hq.not_two_dvd_nat
  rw [ho] at h
  exact ⟨T, h⟩

end Erdos1160

/-- info: 'Erdos1160.hasSmallBinaryCoreQuotientAt_of_radical_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hasSmallBinaryCoreQuotientAt_of_radical_quotient
