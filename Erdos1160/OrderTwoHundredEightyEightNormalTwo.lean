module

public import Erdos1160.SplitActionCount
public import Erdos1160.OddPartThreeSplitCount
import all Erdos1160.OrderNinetySixNormalTwo
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderOneHundredFortySeven

/-!
# The normal Sylow two family at order 288

The kernel has order thirty-two and the complement has order nine. It
suffices to count two generator images in a Sylow three subgroup of the
kernel automorphism group, which has order at most nine.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem exists_split_of_card_order_two_hundred_eighty_eight (G : FiniteGrp.{0})
    (hG : Nat.card G = 288) (hn : HasNormalSylowTwo G) :
    ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = 9 ∧ HasSplitPresentation N Q G := by
  obtain ⟨P, hPnormal⟩ := hn
  let : (P : Subgroup G).Normal := hPnormal
  obtain ⟨hP, hindex⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 9) hG (by decide)
  have hcop : Nat.Coprime (Nat.card P) P.index := by rw [hP, hindex]; decide
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hQcard : Nat.card Q = 9 := hQ.symm.index_eq_card.symm.trans hindex
  have hsplit : ∃ φ : Q →* MulAut P, Nonempty (G ≃* P ⋊[φ] Q) :=
    ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩
  exact ⟨FiniteGrp.of P, hP, FiniteGrp.of Q, hQcard, hsplit⟩

/-- At most 15390 group classes of order 288 have a normal Sylow two subgroup. -/
theorem normal_sylow_two_two_hundred_eighty_eight_classes_le :
    gWith HasNormalSylowTwo 288 ≤ 15390 := by
  classical
  let R (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 32 ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 9 ∧ True ∧ HasSplitPresentation N Q E
  have hcover : classesWith HasNormalSylowTwo 288 ⊆ classesWith R 288 := by
    rintro _ ⟨G, ⟨hG, h⟩, rfl⟩
    obtain ⟨N, hN, Q, hQ, hsplit⟩ := exists_split_of_card_order_two_hundred_eighty_eight G hG h
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hsplit⟩, rfl⟩
  have hB (N Q : FiniteGrp.{0}) (hN : Nat.card N = 32) (hQ : Nat.card Q = 9) :
      gWith (HasSplitPresentation N Q) 288 ≤ 81 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 3 (MulAut N) := default
    have hS : Nat.card S ≤ 9 := by
      have h := order_thirty_two_sylow_three_part_le hN S
      split at h <;> omega
    exact gWith_split_le_of_sylow_aut N Q 288 9 2 (IsPGroup.of_card (n := 2) hQ)
      (rank_le_two_of_card_prime_sq Nat.prime_three hQ) S hS (by decide)
  have hR := gWith_split_le_of_kernel_and_complement_bounds
    32 9 288 81 (fun _ => True) (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => hB N Q hN hQ)
  calc
    gWith HasNormalSylowTwo 288 ≤ gWith R 288 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 32 * (g 9 * 81) := hR
    _ ≤ 15390 := by
      rw [g_nine]
      exact Nat.mul_le_mul_right (2 * 81) g_thirty_two_le_ninety_five

/-- info: 'Erdos1160.normal_sylow_two_two_hundred_eighty_eight_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_sylow_two_two_hundred_eighty_eight_classes_le

end Erdos1160
