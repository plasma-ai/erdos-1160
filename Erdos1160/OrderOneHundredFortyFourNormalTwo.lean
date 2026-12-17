module

public import Erdos1160.SplitActionCount
public import Erdos1160.OddPartThreeSplitCount
import Erdos1160.OrderFortyEightNormalThree
import all Erdos1160.OrderFortyEightNormalTwo
import Erdos1160.OrderOneHundredFortySeven

/-!
# The normal Sylow two family at order one hundred forty-four

The kernel has order sixteen and the complement has order nine.
Every action is represented in a Sylow three subgroup of the kernel
automorphism group, whose order is at most nine.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem exists_split_of_card_order_one_hundred_forty_four (G : FiniteGrp.{0})
    (hG : Nat.card G = 144) (hn : HasNormalSylowTwo G) :
    ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = 9 ∧ HasSplitPresentation N Q G := by
  obtain ⟨P, hPnormal⟩ := hn
  let : (P : Subgroup G).Normal := hPnormal
  obtain ⟨hP, hindex⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 9) hG (by decide)
  have hcop : Nat.Coprime (Nat.card P) P.index := by rw [hP, hindex]; decide
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hQcard : Nat.card Q = 9 := hQ.symm.index_eq_card.symm.trans hindex
  have hsplit : ∃ φ : Q →* MulAut P, Nonempty (G ≃* P ⋊[φ] Q) :=
    ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩
  exact ⟨FiniteGrp.of P, hP, FiniteGrp.of Q, hQcard, hsplit⟩

/-- At most 2268 classes of order one hundred forty-four have a normal Sylow two subgroup. -/
theorem normal_sylow_two_one_hundred_forty_four_classes_le :
    gWith HasNormalSylowTwo 144 ≤ 2268 := by
  classical
  let R (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 16 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 9 ∧ True ∧ HasSplitPresentation N Q E
  have hcover : classesWith HasNormalSylowTwo 144 ⊆ classesWith R 144 := by
    rintro _ ⟨G, ⟨hG, h⟩, rfl⟩
    obtain ⟨N, hN, Q, hQ, hsplit⟩ := exists_split_of_card_order_one_hundred_forty_four G hG h
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hsplit⟩, rfl⟩
  have hB (N Q : FiniteGrp.{0}) (hN : Nat.card N = 16) (hQ : Nat.card Q = 9) :
      gWith (HasSplitPresentation N Q) 144 ≤ 81 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 3 (MulAut N) := default
    have hS : Nat.card S ≤ 9 := by
      have h := order_sixteen_sylow_three_part_le hN S
      split at h <;> omega
    exact gWith_split_le_of_sylow_aut N Q 144 9 2 (IsPGroup.of_card (n := 2) hQ)
      (rank_le_two_of_card_prime_sq Nat.prime_three hQ) S hS (by decide)
  have hR := gWith_split_le_of_kernel_and_complement_bounds
    16 9 144 81 (fun _ => True) (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => hB N Q hN hQ)
  calc
    gWith HasNormalSylowTwo 144 ≤ gWith R 144 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 16 * (g 9 * 81) := hR
    _ ≤ 2268 := by
      rw [g_nine]
      exact Nat.mul_le_mul_right (2 * 81) g_sixteen_le_fourteen

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_one_hundred_forty_four_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_one_hundred_forty_four_classes_le
