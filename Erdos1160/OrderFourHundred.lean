module

public import Erdos1160.PrimeSquareSylowTransfer

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FiveSylowFrattini
import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.PrimeSquareAutOrder
import all Erdos1160.OrderFortyEightNormalTwo

/-!
# Groups of order 400

A Sylow subgroup of order 25 is normal or self-normalizing. In the second
case, transfer gives the normal complement of order 16. For the first
case, separate the unique complement of generator rank four.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem order_four_hundred_two_actions_le (N Q : FiniteGrp.{0}) {d : ℕ}
    (hN : Nat.card N = 25) (hQ : Nat.card Q = 16) (hd : Group.rank Q ≤ d) :
    gWith (HasSplitPresentation N Q) 400 ≤ 32 ^ d := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 (MulAut N) := default
  exact gWith_split_le_of_sylow_aut N Q 400 32 d (IsPGroup.of_card (n := 4) hQ) hd
    S (card_sylow_two_mulAut_twenty_five_le hN S) (by decide)

private theorem order_four_hundred_five_actions_le (N Q : FiniteGrp.{0})
    (hN : Nat.card N = 16) (hQ : Nat.card Q = 25) :
    gWith (HasSplitPresentation N Q) 400 ≤ 8 ^ 2 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let S : Sylow 5 (MulAut N) := default
  have hS := card_sylow_five_mulAut_of_isPGroup_two_le (IsPGroup.of_card (n := 4) hN) S
  have hr := rank_le_of_card_two_pow N (show Nat.card N = 2 ^ 4 from hN)
  have hS8 : Nat.card S ≤ 8 :=
    hS.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 * (Group.rank N / 4) ≤ 3 by omega))
  exact gWith_split_le_of_sylow_aut N Q 400 8 2 (IsPGroup.of_card (n := 2) hQ)
    (rank_le_two_of_card_prime_sq Nat.prime_five hQ) S hS8 (by decide)

/-- There are at most 3016448 isomorphism classes of groups of order 400. -/
theorem g_four_hundred_le : g 400 ≤ 3016448 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P (k m : ℕ) (R : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = k ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = m ∧ R Q ∧ HasSplitPresentation N Q E
  let E4 := FiniteGrp.of (Multiplicative (Fin 4 → ZMod 2))
  let A := classesWith (P 25 16 (fun Q => Group.rank Q ≤ 3)) 400
  let B := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 25 ∧ HasSplitPresentation N E4 E) 400
  let C := classesWith (P 16 25 (fun _ => True)) 400
  have hE4card : Nat.card E4 = 16 := by
    change Nat.card (Fin 4 → ZMod 2) = 16
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    rfl
  have hcount (d : ℕ) (hd : d ∣ 16) (he : d ≡ 1 [MOD 5]) : d = 1 ∨ d = 16 := by
    have hd16 := Nat.le_of_dvd (by decide : 0 < 16) hd
    have h : ∀ x : Fin 17, (x : ℕ) ∣ 16 → (x : ℕ) ≡ 1 [MOD 5] → (x : ℕ) = 1 ∨ (x : ℕ) = 16 := by
      decide +kernel
    exact h ⟨d, by omega⟩ hd he
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 400} ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    rcases split_prime_sq_mul_of_sylow_count_eq_one_or_index (p := 5) (m := 16)
      (by decide) hcount G hG with ⟨N, Q, hN, hQ, hs⟩ | ⟨N, Q, hN, hQ, hs⟩
    · by_cases hQl : Group.rank Q ≤ 3
      · exact Or.inl (Or.inl ⟨G, ⟨hG, N, hN, Q, hQ, hQl, hs⟩, rfl⟩)
      have hQle := rank_le_of_card_two_pow Q (show Nat.card Q = 2 ^ 4 from hQ)
      have hQr : Group.rank Q = 4 := by omega
      obtain ⟨f⟩ := (cls_eq_iff _ E4).mp
        (cls_eq_binaryFour_of_rank (IsPGroup.of_card (n := 4) hQ) hQ hQr)
      obtain ⟨φ, ⟨e⟩⟩ := hs
      exact Or.inl (Or.inr ⟨G, ⟨hG, N, hN, _, ⟨e.trans
        (SemidirectProduct.congr' (MulEquiv.refl N) f)⟩⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hs⟩, rfl⟩
  have h25 := g_prime_sq Nat.prime_five
  have hA : A.ncard ≤ 2 * (14 * 32 ^ 3) := by
    have h := gWith_split_le_of_kernel_and_complement_bounds 25 16 400 (32 ^ 3)
      (fun Q => Group.rank Q ≤ 3)
      (fun _ _ e hr => (Group.rank_congr e).trans_le hr)
      (fun N Q hN hQ hr => order_four_hundred_two_actions_le N Q hN hQ hr)
    exact h.trans (Nat.mul_le_mul h25.le (Nat.mul_le_mul_right _ g_sixteen_le_fourteen))
  have hB : B.ncard ≤ 2 * 32 ^ 4 := by
    have h := gWith_split_le_of_fixed_complement_bound E4 25 400 (32 ^ 4)
      (fun N hN => order_four_hundred_two_actions_le N E4 hN hE4card
        (rank_le_of_card_two_pow E4 (show Nat.card E4 = 2 ^ 4 from hE4card)))
    exact h.trans (Nat.mul_le_mul_right _ h25.le)
  have hC : C.ncard ≤ 14 * (2 * 8 ^ 2) := by
    have h := gWith_split_le_of_kernel_and_complement_bounds 16 25 400 (8 ^ 2)
      (fun _ => True) (fun _ _ _ _ => trivial)
      (fun N Q hN hQ _ => order_four_hundred_five_actions_le N Q hN hQ)
    exact h.trans (Nat.mul_le_mul g_sixteen_le_fourteen (Nat.mul_le_mul_right _ h25.le))
  calc
    g 400 ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover
      (((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard + C.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 3016448 := Nat.add_le_add (Nat.add_le_add hA hB) hC

/-- info: 'Erdos1160.g_four_hundred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_four_hundred_le

end Erdos1160
