module

public import Erdos1160.LargePrimeDihedralTailBudget
public import Erdos1160.PrimeDihedralExtensionCount
public import Erdos1160.PrimeThreeModFourDihedral

@[expose] public section

open Finset CategoryTheory

namespace Erdos1160

/-- The groups with no normal Sylow-two complement family at orders
`2^(k+1)*p`, for `p ≡ 3 (mod 4)`, fit the dihedral extension count. -/
theorem gWith_nonnormal_two_prime_three_mod_four_le (k p : ℕ) (hp : p.Prime)
    (hp4 : p % 4 = 3) :
    gWith (fun G => ¬ HasNormalSylowTwoWithNilpotentComplement p G) (2 ^ (k + 1) * p) ≤
      2 ^ (k ^ 2 + 4 * k + 2) * g (2 ^ k) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hcover :
      gWith (fun G => ¬ HasNormalSylowTwoWithNilpotentComplement p G) (2 ^ (k + 1) * p) ≤
        gWith (ExtensionOfKernelOrder (2 ^ k) (DihedralGroup p)) (2 ^ (k + 1) * p) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, hno⟩
    have hTwo : ¬ HasNormalSylowTwo G := by
      intro h
      let P : Sylow p G := default
      have hP := (sylow_card_index_of_card_eq_two_pow_mul_prime P hp2 hG).1
      exact hno ⟨h, P.toSubgroup, hP, P.isPGroup'.isNilpotent⟩
    exact ⟨hG, by
      simpa only [Nat.add_sub_cancel] using
        extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two G hG hp4 hTwo⟩
  apply hcover.trans
  rw [pow_succ, mul_assoc]
  apply (gWith_extensionOfKernelOrder_dihedralPrime_le hp2 k).trans
  rw [mul_comm (g (2 ^ k))]
  exact Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by rw [pow_two]; omega))

/-- The even orders with prime odd part congruent to three modulo four
fit their own tail allowance when the normal Sylow-two family is excluded. -/
theorem mul_sum_large_prime_three_mod_four_classes_le {M C m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m)
    (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with
      17 ≤ oddPart n ∧ (oddPart n).Prime ∧ 2 ∣ n ∧ oddPart n % 4 = 3,
      gWith (fun G => ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n) ≤
        g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ (oddPart n).Prime ∧ 2 ∣ n
  let f (n : ℕ) :=
    if oddPart n % 4 = 3 then
      gWith (fun G => ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n
    else 0
  have hbound (k p : ℕ) (_ : 17 ≤ p) (hp : p.Prime) :
      f (2 ^ (k + 1) * p) ≤ 2 ^ (k ^ 2 + 4 * k + 2) * g (2 ^ k) := by
    have hp2 : p ≠ 2 := by omega
    have hodd : oddPart (2 ^ (k + 1) * p) = p := by
      rw [oddPart, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two
        (hp.odd_of_ne_two hp2).not_two_dvd_nat]
    by_cases hp4 : p % 4 = 3
    · simpa only [f, hodd, ite_eq_left hp4] using gWith_nonnormal_two_prime_three_mod_four_le k p hp hp4
    · simp only [f, hodd, ite_eq_right hp4, Nat.zero_le]
  have h := mul_sum_large_prime_dihedral_classes_le (f := f) hpower hbound hm hM hbudget
  change L * ∑ n ∈ S, (if oddPart n % 4 = 3 then _ else 0) ≤ _ at h
  rw [← Finset.sum_filter] at h
  simpa only [S, Finset.filter_filter, and_assoc] using h

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_prime_three_mod_four_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_prime_three_mod_four_classes_le
