module

public import Erdos1160.MixedOddThreePrefixBudget
public import Erdos1160.MixedOddThreePrefixCount

/-!
# Finite prefixes for the mixed odd-part-three tail
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem mixed_odd_three_prefix_le_of_anchor {L m : ℕ}
    (h : 128 * (L + 2) * g (2 ^ L) * 2 ^ (L ^ 2 + 3 * L) ≤ g (2 ^ m)) :
    128 * (∑ a ∈ range (L + 2),
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a)) ≤
      g (2 ^ m) := by
  apply (Nat.mul_le_mul_left 128 (mixed_odd_three_prefix_sum_le L)).trans
  simpa only [Nat.mul_assoc] using h

/-- A finite prefix of mixed classes fits the dyadic budget when the Higman
exponent gap absorbs the uniform dihedral kernel bound. -/
theorem mixed_odd_three_prefix_le {M C L m A : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ L + 1) (hm : 7 ≤ m)
    (hconst : 128 * (L + 2) * C ≤ 2 ^ A)
    (hgap : higmanExponent (L + 1) + ((L ^ 2 + 2 * L + A : ℕ) : ℝ) ≤ higmanExponent m) :
    128 * (∑ a ∈ range (L + 2),
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a)) ≤
      g (2 ^ m) :=
  mixed_odd_three_prefix_le_of_anchor (mixedOddThree_prefix_anchor_le hpower hM hm hconst hgap)

/-- All mixed classes through order `3 * 2 ^ 257` fit the budget at `2 ^ 262`. -/
theorem mixed_odd_three_prefix_256_le {M : ℕ} (hpower : PowerUpperBound M 7)
    (hM : M ≤ 257) :
    128 * (∑ a ∈ range (256 + 2),
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a)) ≤
      g (2 ^ 262) :=
  mixed_odd_three_prefix_le_of_anchor (L := 256) (mixedOddThree_prefix_anchor_256_le hpower hM)

/-- All mixed classes through order `3 * 2 ^ 513` fit the budget at `2 ^ 518`. -/
theorem mixed_odd_three_prefix_512_le {M : ℕ} (hpower : PowerUpperBound M 7)
    (hM : M ≤ 513) :
    128 * (∑ a ∈ range (512 + 2),
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a)) ≤
      g (2 ^ 518) :=
  mixed_odd_three_prefix_le_of_anchor (L := 512) (mixedOddThree_prefix_anchor_512_le hpower hM)

end Erdos1160

/-- info: 'Erdos1160.mixed_odd_three_prefix_256_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_odd_three_prefix_256_le

/-- info: 'Erdos1160.mixed_odd_three_prefix_512_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_odd_three_prefix_512_le
