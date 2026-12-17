module

public import Erdos1160.NormalPrime
public import Erdos1160.SplitActionCount

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderThreeHundredTwenty
import Erdos1160.PrimeSquareAutOrder
import all Erdos1160.OrderThreeHundredSixtyNormalPrime

/-!
# Normal odd subgroup counts at order 1600
-/

@[expose] public section

namespace Erdos1160

/-- A normal subgroup of order five gives at most 111,848,960 classes. -/
theorem order1600_normal_five_le : gWith (HasNormalPrime 5) 1600 ≤ 111848960 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := normal_prime_le_of_fixed_quotient_bound 5 320 320 fun Q hQ => by
    let P : Sylow 5 Q := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 64) hQ (by decide)
    have hA : Nat.card (Q →* MulAut (CyclicPrime 5)) ≤ 64 :=
      (card_actions_on_prime_le_index_of_coprime 5 (P : Subgroup Q)
        (by rw [hP]; decide)).trans_eq hi
    have hbound := prime_kernel_extensions_le_of_sylow_restriction 5 64 1 64 Q hQ (by decide) hA
    have hnum : 64 * 5 ^ ((1 : ℕ) + 1).choose 2 = 320 := by decide
    simpa only [hQ, hnum] using hbound
  exact h.trans (Nat.mul_le_mul_left 320 g_three_hundred_twenty_le)

private theorem order1600_split_of_normal_twenty_five (G : FiniteGrp.{0}) (hG : Nat.card G = 1600)
    (h : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) :
    ∃ N Q : FiniteGrp.{0}, Nat.card N = 25 ∧ Nat.card Q = 64 ∧ HasSplitPresentation N Q G := by
  obtain ⟨N, hn, hN⟩ := h
  let : N.Normal := hn
  have hidx : N.index = 64 := by
    have hp := N.card_mul_index
    rw [hN, hG] at hp
    omega
  have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  exact ⟨FiniteGrp.of N, FiniteGrp.of Q, hN, hQ.symm.index_eq_card.symm.trans hidx,
    _, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩

/-- There are at most 2,293,512,536,064 classes with a normal subgroup of order 25. -/
theorem order1600_normal_twenty_five_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 1600 ≤
      2293512536064 := by
  let R (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 25 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 64 ∧ True ∧ HasSplitPresentation N Q E
  have hcover : classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 1600 ⊆
      classesWith R 1600 := by
    rintro _ ⟨G, ⟨hG, h⟩, rfl⟩
    obtain ⟨N, Q, hN, hQ, hs⟩ := order1600_split_of_normal_twenty_five G hG h
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hs⟩, rfl⟩
  have hB (N Q : FiniteGrp.{0}) (hN : Nat.card N = 25) (hQ : Nat.card Q = 64) :
      gWith (HasSplitPresentation N Q) 1600 ≤ 32 ^ 6 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
      DFunLike.coe_injective
    let S : Sylow 2 (MulAut N) := default
    exact gWith_split_le_of_sylow_aut N Q 1600 32 6 (IsPGroup.of_card (n := 6) hQ)
      (rank_le_of_card_two_pow Q hQ) S (card_sylow_two_mulAut_twenty_five_le hN S) (by decide)
  have hR := gWith_split_le_of_kernel_and_complement_bounds
    25 64 1600 (32 ^ 6) (fun _ => True) (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => hB N Q hN hQ)
  calc
    _ ≤ gWith R 1600 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 25 * (g 64 * 32 ^ 6) := hR
    _ ≤ 2293512536064 := by
      rw [show (25 : ℕ) = 5 ^ 2 by decide, g_prime_sq Nat.prime_five]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g_sixty_four_le_1068)

end Erdos1160

/-- info: 'Erdos1160.order1600_normal_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1600_normal_five_le

/-- info: 'Erdos1160.order1600_normal_twenty_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1600_normal_twenty_five_le
