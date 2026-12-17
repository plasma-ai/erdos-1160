module

public import Erdos1160.Definitions

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.OrderOneHundredTwelve
import Erdos1160.OrderSevenHundredEightyFourSylow
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SplitActionCount
import all Erdos1160.OrderThreeHundredSixtyNormalPrime

/-!
# Groups of order seven hundred eighty-four

The Sylow action gives a normal subgroup of order seven or forty-nine.
Restrict the prime-kernel extensions to a Sylow subgroup of the quotient,
and count the split prime-square extensions by Sylow automorphisms.
-/

@[expose] public section

namespace Erdos1160

private theorem normal_seven_order_seven_hundred_eighty_four_le :
    gWith (HasNormalPrime 7) 784 ≤ 28224 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h := normal_prime_le_of_fixed_quotient_bound 7 112 112 fun Q hQ => by
    let P : Sylow 7 Q := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 16) hQ (by decide)
    have hA : Nat.card (Q →* MulAut (CyclicPrime 7)) ≤ 16 :=
      (card_actions_on_prime_le_index_of_coprime 7 (P : Subgroup Q)
        (by rw [hP]; decide)).trans_eq hi
    have he := prime_kernel_extensions_le_of_sylow_restriction 7 16 1 16 Q hQ (by decide) hA
    have hnum : 16 * 7 ^ ((1 : ℕ) + 1).choose 2 = 112 := by decide
    simpa only [hQ, hnum] using he
  exact h.trans (Nat.mul_le_mul_left 112 g_one_hundred_twelve_le_two_hundred_fifty_two)

private theorem normal_forty_nine_order_seven_hundred_eighty_four_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) 784 ≤
      29360128 := by
  let R (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 49 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 16 ∧ True ∧ HasSplitPresentation N Q E
  have hcover : classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) 784 ⊆
      classesWith R 784 := by
    rintro _ ⟨G, ⟨hG, N, hn, hN⟩, rfl⟩
    let : N.Normal := hn
    have hidx : N.index = 16 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    exact ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q,
      hQ.symm.index_eq_card.symm.trans hidx, trivial,
      _, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩, rfl⟩
  have hB (N Q : FiniteGrp.{0}) (hN : Nat.card N = 49) (hQ : Nat.card Q = 16) :
      gWith (HasSplitPresentation N Q) 784 ≤ 32 ^ 4 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Finite (MulAut N) := Finite.of_injective
      (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
    let S : Sylow 2 (MulAut N) := default
    exact gWith_split_le_of_sylow_aut N Q 784 32 4 (IsPGroup.of_card (n := 4) hQ)
      (rank_le_of_card_two_pow Q hQ) S (card_sylow_two_mulAut_forty_nine_le hN S) (by decide)
  calc
    _ ≤ gWith R 784 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 49 * (g 16 * 32 ^ 4) := gWith_split_le_of_kernel_and_complement_bounds
      49 16 784 (32 ^ 4) (fun _ => True) (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => hB N Q hN hQ)
    _ ≤ 29360128 := by
      rw [show (49 : ℕ) = 7 ^ 2 by decide, g_prime_sq Nat.prime_seven]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g_sixteen_le_fourteen)

/-- There are at most 29,388,352 groups of order 784 up to isomorphism. -/
theorem g_seven_hundred_eighty_four_le : g 784 ≤ 29388352 := by
  let A := classesWith (HasNormalPrime 7) 784
  let B := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) 784
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 784} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hn, h | h⟩ := exists_normal_seven_or_forty_nine_of_card_seven_hundred_eighty_four hG
    · exact Or.inl ⟨G, ⟨hG, N, hn, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hn, h⟩, rfl⟩
  have hfin : (A ∪ B).Finite := (classesWith_finite _ _).union (classesWith_finite _ _)
  exact (Set.ncard_le_ncard hcover hfin).trans
    ((Set.ncard_union_le A B).trans (Nat.add_le_add normal_seven_order_seven_hundred_eighty_four_le
      normal_forty_nine_order_seven_hundred_eighty_four_le))

end Erdos1160

/-- info: 'Erdos1160.g_seven_hundred_eighty_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seven_hundred_eighty_four_le
