module

public import Erdos1160.Definitions

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.Order1600SylowCore
import Erdos1160.Order640Count
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SplitActionCount

import all Erdos1160.OrderThreeHundredSixtyNormalPrime

import Mathlib.GroupTheory.SchurZassenhaus

/-!
# An upper bound for the number of groups of order 3200
-/

@[expose] public section

namespace Erdos1160

private theorem order3200_normal_five_le : gWith (HasNormalPrime 5) 3200 ≤ 53273541120 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := normal_prime_le_of_fixed_quotient_bound 5 640 640 fun Q hQ => by
    let P : Sylow 5 Q := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 128) hQ (by decide)
    have hA : Nat.card (Q →* MulAut (CyclicPrime 5)) ≤ 128 :=
      (card_actions_on_prime_le_index_of_coprime 5 (P : Subgroup Q)
        (by rw [hP]; decide)).trans_eq hi
    have hbound := prime_kernel_extensions_le_of_sylow_restriction 5 128 1 128 Q hQ (by decide) hA
    have hnum : 128 * 5 ^ ((1 : ℕ) + 1).choose 2 = 640 := by decide
    simpa only [hQ, hnum] using hbound
  exact h.trans (Nat.mul_le_mul_left 640 order640_le)

private theorem order3200_normal_twenty_five_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 3200 ≤
      5041604410736640 := by
  let R (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 25 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 128 ∧ True ∧ HasSplitPresentation N Q E
  have hcover : classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 3200 ⊆
      classesWith R 3200 := by
    rintro _ ⟨G, ⟨hG, N, hn, hN⟩, rfl⟩
    let : N.Normal := hn
    have hi : N.index = 128 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hi]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    exact ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q, hQ.symm.index_eq_card.symm.trans hi,
      trivial, _, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩, rfl⟩
  have hB (N Q : FiniteGrp.{0}) (hN : Nat.card N = 25) (hQ : Nat.card Q = 128) :
      gWith (HasSplitPresentation N Q) 3200 ≤ 32 ^ 7 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
      DFunLike.coe_injective
    let S : Sylow 2 (MulAut N) := default
    exact gWith_split_le_of_sylow_aut N Q 3200 32 7 (IsPGroup.of_card (n := 7) hQ)
      (rank_le_of_card_two_pow Q hQ) S (card_sylow_two_mulAut_twenty_five_le hN S) (by decide)
  have hR := gWith_split_le_of_kernel_and_complement_bounds
    25 128 3200 (32 ^ 7) (fun _ => True) (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => hB N Q hN hQ)
  calc
    _ ≤ gWith R 3200 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 25 * (g 128 * 32 ^ 7) := hR
    _ ≤ 5041604410736640 := by
      rw [show (25 : ℕ) = 5 ^ 2 by decide, g_prime_sq Nat.prime_five]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g_one_hundred_twenty_eight_le_73365)

/-- The normal odd subgroup count covers all groups of order 3200. -/
theorem g_order3200_le : g 3200 ≤ 5041657684277760 := by
  let A := classesWith (HasNormalPrime 5) 3200
  let B := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) 3200
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 3200} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hn, h | h⟩ := order3200_normal_five_or_twenty_five hG
    · exact Or.inl ⟨G, ⟨hG, N, hn, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hn, h⟩, rfl⟩
  have hA : A.ncard ≤ 53273541120 := order3200_normal_five_le
  have hB : B.ncard ≤ 5041604410736640 := order3200_normal_twenty_five_le
  have hAB := Set.ncard_union_le A B
  exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))).trans
    (by omega)

end Erdos1160
