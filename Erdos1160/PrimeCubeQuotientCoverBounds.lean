module

public import Erdos1160.PrimeCubeAutRank
public import Erdos1160.PrimeCubeQuotientCover

/-!
# Bounded quotient representative families at odd part prime cube
-/

public section

namespace Erdos1160

/-- For an odd prime and a fixed binary exponent, the quotient
representatives are bounded by the Hall subgroup count and the fourth
power of the binary automorphism bound. -/
noncomputable def primeCubeQuotientCover (p u : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    PrimeCubeQuotientCover p u :=
  primeCubeQuotientCoverOfSylowBounds p u hp2
    (fun _ hA S => card_sylow_two_mulAut_odd_prime_cube_le hp2 hA S)
    (fun _ hA S L => rank_subgroup_sylow_two_mulAut_odd_prime_cube_le_four hp2 hA S L)

end Erdos1160

/-- info: 'Erdos1160.primeCubeQuotientCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.primeCubeQuotientCover
