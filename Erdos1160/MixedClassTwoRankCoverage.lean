module

public import Erdos1160.MixedClassTwoImageBudget

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- At generator rank at most five twelfths of the order exponent, a binary
kernel with central elementary squares satisfies the Frattini image cutoff. -/
theorem hasMixedClassTwoSmallImage_of_rank_le (n : ℕ) (hn : 192 ≤ n)
    (N : FiniteGrp.{0}) (hN : Nat.card N = 2 ^ n)
    (hclass : Higman.HasCentralElementarySquares N) (hrank : 12 * Group.rank N ≤ 5 * n) :
    HasMixedClassTwoSmallImage n N := by
  let d := Group.rank N
  let : Finite (MulAut (N ⧸ frattini N)) := Finite.of_injective
    (fun e : MulAut (N ⧸ frattini N) => (e : N ⧸ frattini N → N ⧸ frattini N))
    DFunLike.coe_injective
  have hcard : Nat.card (frattiniQuotientMulAut N).range ≤ 2 ^ (d * d) := by
    have h := Subgroup.card_le_of_le
      (show (frattiniQuotientMulAut N).range ≤ ⊤ from le_top)
    rw [Subgroup.card_top, card_mulAut_frattini_quotient_eq_glCard (IsPGroup.of_card hN)] at h
    exact h.trans (Higman.glCard_le d)
  have hd : (12 * d) ^ 2 ≤ (5 * n) ^ 2 := Nat.pow_le_pow_left hrank 2
  rw [mul_pow, mul_pow] at hd
  norm_num at hd
  have hnsq : 192 * n ≤ n ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right n hn
  have hfloor : (d * d + 4 * n) * 36 ≤ 7 * n ^ 2 := by nlinarith only [hd, hnsq]
  have hbudget : d * d ≤ 7 * n ^ 2 / 36 - 4 * n := by omega
  exact ⟨hclass, hcard.trans (Nat.pow_le_pow_right (by decide) hbudget)⟩

end Erdos1160

/-- info: 'Erdos1160.hasMixedClassTwoSmallImage_of_rank_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hasMixedClassTwoSmallImage_of_rank_le
