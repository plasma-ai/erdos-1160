module

public import Erdos1160.OrderOneThousandEightSplitFiveHundredFour

import Erdos1160.OrderFiveHundredFourSimple

/-!
# A split simple kernel from index two at order 1008

A normal subgroup of index two contains the Sylow seven subgroups.
It has order 504 and the thirty-six Sylow seven subgroups make it simple.
An involution outside it supplies the splitting.
-/

@[expose] public section

namespace Erdos1160

/-- A normal index-two subgroup missing an involution in the thirty-six
Sylow seven case gives a split extension with simple kernel. -/
theorem has_simple_five_hundred_four_split_of_index_two_involution
    (G : FiniteGrp.{0}) (hG : Nat.card G = 1008) (h7 : Nat.card (Sylow 7 G) = 36)
    (H : Subgroup G) [H.Normal] (hidx : H.index = 2) {t : G}
    (ht : orderOf t = 2) (htH : t ∉ H) : HasSimpleFiveHundredFourSplit G := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hH : Nat.card H = 504 := by
    have h := H.card_mul_index
    rw [hidx, hG] at h
    omega
  have hP (P : Sylow 7 G) : (P : Subgroup G) ≤ H := by
    have hc : Nat.card P = 7 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)).1
    intro x hx
    let q := QuotientGroup.mk' H
    have hq : Nat.card (G ⧸ H) = 2 := H.index_eq_card.symm.trans hidx
    have hd7 : orderOf (q x) ∣ 7 := (orderOf_map_dvd q x).trans (hc ▸ P.toSubgroup.orderOf_dvd_natCard hx)
    have hd2 : orderOf (q x) ∣ 2 := hq ▸ orderOf_dvd_natCard (q x)
    exact (QuotientGroup.eq_one_iff x).mp
      (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) hd7 hd2))
  let f (P : Sylow 7 G) := P.subtype (hP P)
  have hf : Function.Injective f := fun _ _ he => Sylow.subtype_injective he
  have hl : 36 ≤ Nat.card (Sylow 7 H) := h7 ▸ Nat.card_le_card_of_injective f hf
  let P : Sylow 7 H := default
  have hi : P.index = 72 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hH (by decide)).2
  have hc : Nat.card (Sylow 7 H) = 36 := by
    rcases card_sylow_seven_cases_of_index_dvd_seventy_two P (hi ▸ dvd_rfl) with h | h | h
    · omega
    · omega
    · exact h
  have hs := isSimpleGroup_of_card_sylow_seven_eq_thirty_six_order_five_hundred_four hH hc
  let T := Subgroup.zpowers t
  have hT : Nat.card T = 2 := (Nat.card_zpowers t).trans ht
  have hdisj : Disjoint H T := by
    rw [disjoint_iff]
    have hd : Nat.card (H ⊓ T : Subgroup G) ∣ 2 :=
      hT ▸ Subgroup.card_dvd_of_le inf_le_right
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact (H ⊓ T).eq_bot_of_card_eq h
    · have he : H ⊓ T = T := Subgroup.eq_of_le_of_card_ge inf_le_right (hT.trans h.symm).le
      have hmem : t ∈ H ⊓ T := he.symm ▸ Subgroup.mem_zpowers t
      exact (htH ((inf_le_left : H ⊓ T ≤ H) hmem)).elim
  have hcomp : H.IsComplement' T :=
    Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [hH, hT, hG]) hdisj
  let e : T ≃* CyclicPrime 2 := mulEquivOfPrimeCardEq hT (Nat.card_zmod 2)
  let w := (SemidirectProduct.mulEquivSubgroup hcomp).symm.trans
    (SemidirectProduct.congr' (MulEquiv.refl H) e)
  exact ⟨FiniteGrp.of H, hH, hs, _, ⟨w⟩⟩

end Erdos1160

/-- info: 'Erdos1160.has_simple_five_hundred_four_split_of_index_two_involution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.has_simple_five_hundred_four_split_of_index_two_involution
