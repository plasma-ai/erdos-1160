module

public import Erdos1160.DihedralLargeMovingCount
public import Erdos1160.NormalTwoFixedFrattiniLargeMovingCount
public import Erdos1160.OddThreeCoreSquareRemainder

/-! # The odd-part-three remainder after counting the large moving subspaces -/

@[expose] public section

namespace Erdos1160

/-- At order three times a power of two, these are the nonnormal Sylow-three
groups left after covering the central-square and large-moving-rank families. -/
def HasRemainingOddThreeCore (a : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalThree G ∧ ¬ HasCentralElementaryCoreSquares G ∧
    ¬ HasNormalTwoFixedFrattiniMovingRank a (if 315 ≤ a then (a + 9) / 10 else (a + 5) / 6) G ∧
    ¬ (if 330 ≤ a - 1 then HasDihedralFixedFrattiniMovingRank 5 (a - 1)
      else HasDihedralFixedFrattiniLargeMovingRank (a - 1)) G

/-- From binary exponent 83, the exceptional replacements and the remaining
cores need to fit within 31/32 of the binary groups outside the replacement. -/
theorem g_three_mul_two_pow_le_of_fixed_frattini_remainder {k : ℕ} (hk : 81 ≤ k)
    (hrem : 32 * (2 ^ (2 * (k + 1) + 1) * g (2 ^ (k + 1)) +
      2 ^ (2 * k + 1) * g (2 ^ k) +
      gWith (HasRemainingOddThreeCore (k + 2)) (3 * 2 ^ (k + 2))) ≤
      31 * gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (k + 4))) :
    g (3 * 2 ^ (k + 2)) ≤ g (2 ^ (k + 4)) := by
  apply g_three_mul_two_pow_le_of_core_square_remainder (by omega)
  let P (G : FiniteGrp.{0}) := ¬ HasNormalThree G ∧ ¬ HasCentralElementaryCoreSquares G
  let a := k + 2
  let c := k + 1
  let N := HasNormalTwoFixedFrattiniMovingRank a (if 315 ≤ a then (a + 9) / 10 else (a + 5) / 6)
  let D := if 330 ≤ c then HasDihedralFixedFrattiniMovingRank 5 c
    else HasDihedralFixedFrattiniLargeMovingRank c
  let R := HasRemainingOddThreeCore (k + 2)
  let n := 3 * 2 ^ (k + 2)
  have hsplit := gWith_le_add_of_order_cover (n := n) (P := P) (Q := N)
    (R := fun G => P G ∧ ¬ N G) (fun G _ h => (em (N G)).imp id (And.intro h))
  have hrest := gWith_le_add_of_order_cover (n := n) (P := fun G => P G ∧ ¬ N G)
    (Q := D) (R := R) (by
      rintro G _ ⟨⟨h₃, hsq⟩, hN⟩
      by_cases hD : D G
      · exact Or.inl hD
      · exact Or.inr ⟨h₃, hsq, hN, hD⟩)
  have hN : 128 * gWith N n ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (k + 2 + 2)) := by
    by_cases h : 315 ≤ a
    · simpa only [N, ite_eq_left h] using mul_gWith_normal_two_fixed_frattini_fifth_moving_le h
    · simpa only [N, ite_eq_right h] using
        mul_gWith_normal_two_fixed_frattini_large_moving_le (n := a) (by dsimp [a]; omega)
  have hD : 128 * gWith D (2 ^ (k + 1) * 6) ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (k + 1 + 3)) := by
    by_cases h : 330 ≤ c
    · simpa only [D, ite_eq_left h] using mul_gWith_dihedral_fixed_frattini_moving_fifth_le h
    · simpa only [D, ite_eq_right h] using
        mul_gWith_dihedral_fixed_frattini_large_moving_le (n := c) (by dsimp [c]; omega)
  rw [show k + 2 + 2 = k + 4 by omega] at hN
  rw [show k + 1 + 3 = k + 4 by omega,
    show 2 ^ (k + 1) * 6 = 3 * 2 ^ (k + 2) by rw [pow_succ _ (k + 1)]; ring] at hD
  change 128 * gWith N n ≤ _ at hN
  change 128 * gWith D n ≤ _ at hD
  change 32 * (_ + _ + gWith R n) ≤ _ at hrem
  change 64 * (_ + _ + gWith P n) ≤ _
  omega

end Erdos1160

/-- info: 'Erdos1160.g_three_mul_two_pow_le_of_fixed_frattini_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_mul_two_pow_le_of_fixed_frattini_remainder
