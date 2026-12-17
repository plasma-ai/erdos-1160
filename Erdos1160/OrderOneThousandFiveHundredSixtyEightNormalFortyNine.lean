module

public import Erdos1160.Classes

import Erdos1160.NormalAbelianHallCount
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SplitActionCount

/-!
# The normal Sylow seven family at order 1568

A normal subgroup of order 49 has a complement of order 32. The action
lies in a Sylow two subgroup of the kernel automorphism group, of order
at most 32. Only seven complement classes can have rank at least four.
-/

@[expose] public section

namespace Erdos1160

/-- A normal subgroup of order 49 occurs in at most 475,987,968 classes at order 1568. -/
theorem gWith_normal_forty_nine_order_one_thousand_five_hundred_sixty_eight_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) 1568 ≤
      475987968 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F (R : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 49 ∧ True ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = 32 ∧ R Q ∧ HasSplitPresentation N Q E
  have hg49 : gWith (fun _ => True) 49 = 2 := by
    rw [show gWith (fun _ => True) 49 = g 49 by simp [gWith, g]]
    exact g_prime_sq Nat.prime_seven
  have hcount (R : FiniteGrp.{0} → Prop) (d : ℕ)
      (hr : ∀ Q : FiniteGrp.{0}, Nat.card Q = 32 → R Q → Group.rank Q ≤ d) :
      gWith (F R) 1568 ≤ 2 * (gWith R 32 * 32 ^ d) := by
    have h := gWith_semidirect_classes_le (fun _ => True) R 49 32 (32 ^ d)
      (fun N Q hN _ hQ hR => by
        let : Finite (MulAut N) := Finite.of_injective
          (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
        let S : Sylow 2 (MulAut N) := default
        exact gWith_split_le_of_sylow_aut N Q 1568 32 d (IsPGroup.of_card (n := 5) hQ)
          (hr Q hQ hR) S (card_sylow_two_mulAut_forty_nine_le hN S) (by decide))
    rw [hg49] at h
    exact h
  let L (Q : FiniteGrp.{0}) := Group.rank Q ≤ 3
  let U (Q : FiniteGrp.{0}) := 4 ≤ Group.rank Q
  have hL : gWith (F L) 1568 ≤ 2 * (95 * 32 ^ 3) := by
    have hsub : classesWith L 32 ⊆ cls '' {Q : FiniteGrp.{0} | Nat.card Q = 32} :=
      Set.image_mono fun _ h => h.1
    have hg : gWith L 32 ≤ g 32 := Set.ncard_le_ncard hsub (classes_finite 32)
    exact (hcount L 3 (fun _ _ h => h)).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (hg.trans g_thirty_two_le_ninety_five)))
  have hU : gWith (F U) 1568 ≤ 2 * (7 * 32 ^ 5) := by
    exact (hcount U 5 (fun Q hQ _ => rank_le_of_card_two_pow Q (a := 5) hQ)).trans
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ g_thirty_two_rank_ge_four_le_seven))
  let A := classesWith (F L) 1568
  let B := classesWith (F U) 1568
  have hcover : classesWith (fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) 1568 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, N, hn, hN⟩, rfl⟩
    let : N.Normal := hn
    have hidx : N.index = 32 := by
      have h := N.card_mul_index
      rw [hN, hG] at h
      omega
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hidx]; decide
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hcard : Nat.card Q = 32 := hQ.symm.index_eq_card.symm.trans hidx
    let e := (SemidirectProduct.mulEquivSubgroup hQ).symm
    by_cases hr : Group.rank Q ≤ 3
    · exact Or.inl ⟨G, ⟨hG, FiniteGrp.of N, hN, trivial, FiniteGrp.of Q, hcard, hr, _, ⟨e⟩⟩, rfl⟩
    · have hge : 4 ≤ Group.rank Q := by omega
      exact Or.inr ⟨G, ⟨hG, FiniteGrp.of N, hN, trivial, FiniteGrp.of Q, hcard, hge, _, ⟨e⟩⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 475987968 := Nat.add_le_add hL hU

end Erdos1160

/--
info: 'Erdos1160.gWith_normal_forty_nine_order_one_thousand_five_hundred_sixty_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_normal_forty_nine_order_one_thousand_five_hundred_sixty_eight_le
