module

public import Erdos1160.OrderThreeHundredSylow

import all Erdos1160.FullIndexPrimeSylowCount
import Erdos1160.OrderFourHundredFiftyActions
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.OrderThreeHundredCentral
import Erdos1160.OrderTwelve
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SylowCore

/-!
# Groups of order 300

A normal Sylow subgroup of order 25 gives a split extension. The
cyclic and elementary abelian kernels have different automorphism
orders. The nonnormal Sylow family is the cyclic-by-alternating
direct product.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem gWith_order_three_hundred_fixed_split_le
    (N Q : FiniteGrp.{0}) (hN : Nat.card N = 25) (hQ : Nat.card Q = 12) :
    gWith (HasSplitPresentation N Q) 300 ≤ 32 ^ 2 * Nat.card (MulAut N) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 3) hQ (by decide)).1
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 4) hQ (by decide)).1
  let K := Subgroup.closure ((P : Set Q) ∪ (R : Set Q))
  have hPK : (P : Subgroup Q) ≤ K := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  have hRK : (R : Subgroup Q) ≤ K := fun _ hx => Subgroup.subset_closure (Or.inr hx)
  have h4 : 4 ∣ Nat.card K := hP ▸ Subgroup.card_dvd_of_le hPK
  have h3 : 3 ∣ Nat.card K := hR ▸ Subgroup.card_dvd_of_le hRK
  have h12 : 12 ∣ Nat.card K := Nat.lcm_dvd h4 h3
  have hgen : K = ⊤ := by
    apply K.eq_top_of_card_eq
    apply Nat.le_antisymm (Subgroup.card_le_of_le (show K ≤ ⊤ from le_top) |>.trans_eq Subgroup.card_top)
    rw [hQ]
    exact Nat.le_of_dvd Nat.card_pos h12
  let : Finite (MulAut N) := Finite.of_injective
    (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  have hS := card_sylow_two_mulAut_twenty_five_le hN S
  have hPrank := rank_le_two_of_card_prime_sq Nat.prime_two hP
  have hRrank := rank_le_prime_factor_length R
  rw [hR] at hRrank
  calc
    _ ≤ Nat.card S ^ Group.rank P * Nat.card (MulAut N) ^ Group.rank R :=
      gWith_split_le_of_sylow_restricted_action N Q 300 P R hgen P.isPGroup' S
    _ ≤ 32 ^ 2 * Nat.card (MulAut N) ^ 1 := Nat.mul_le_mul
      ((Nat.pow_le_pow_left hS _).trans (Nat.pow_le_pow_right (by decide) hPrank))
      (Nat.pow_le_pow_right Nat.card_pos (hRrank.trans (by decide +kernel)))
    _ = _ := by rw [pow_one]

private def OrderThreeHundredKernelFamily (N G : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 12 ∧ HasSplitPresentation N Q G

private theorem gWith_order_three_hundred_kernel_family_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 25) :
    gWith (OrderThreeHundredKernelFamily N) 300 ≤ g 12 * (32 ^ 2 * Nat.card (MulAut N)) := by
  apply gWith_by_kernel_le
  · rintro Q Q' E e ⟨φ, ⟨u⟩⟩
    exact ⟨_, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl N) e.symm)⟩⟩
  · intro Q hQ
    exact gWith_order_three_hundred_fixed_split_le N Q hN hQ

/-- There are at most 3584001 isomorphism classes of groups of order 300. -/
theorem g_three_hundred_le : g 300 ≤ 3584001 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let K₁ := FiniteGrp.of (Multiplicative (ZMod 25))
  let K₂ := FiniteGrp.of (Multiplicative (ZMod 5 × ZMod 5))
  let D := FiniteGrp.of (CyclicPrime 5 × alternatingGroup (Fin 5))
  let A := classesWith (OrderThreeHundredKernelFamily K₁) 300
  let B := classesWith (OrderThreeHundredKernelFamily K₂) 300
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 300} ⊆ (A ∪ B) ∪ {cls D} := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_three_hundred_sylow_five_cases hG with ⟨P, hPn, hP⟩ | ⟨K, _, hK, ⟨e⟩⟩
    · let : P.Normal := hPn
      have hidx : P.index = 12 := by
        have h := P.card_mul_index
        rw [hP, hG] at h
        omega
      have hcop : (Nat.card P).Coprime P.index := by rw [hP, hidx]; decide
      obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime hcop
      have hQcard := hQ.symm.index_eq_card.symm.trans hidx
      let e := (SemidirectProduct.mulEquivSubgroup hQ).symm
      rcases order_prime_square_models Nat.prime_five (FiniteGrp.of P) hP with h | h
      · obtain ⟨u⟩ := h
        let v := e.trans (SemidirectProduct.congr' u (MulEquiv.refl Q))
        exact Or.inl (Or.inl ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨v⟩⟩, rfl⟩)
      · obtain ⟨u⟩ := h
        let v := e.trans (SemidirectProduct.congr' u (MulEquiv.refl Q))
        exact Or.inl (Or.inr ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, _, ⟨v⟩⟩, rfl⟩)
    · exact Or.inr ((cls_eq_iff G D).mpr
        (order_three_hundred_mulEquiv_cyclic_five_prod_alternating_five hG K hK e))
  have hK₁ : Nat.card K₁ = 25 := by change Nat.card (CyclicPrime 25) = 25; simp [CyclicPrime]
  have hK₂ : Nat.card K₂ = 25 := by
    change Nat.card (ZMod 5 × ZMod 5) = 25
    rw [Nat.card_prod, Nat.card_zmod]
  have hAut₁ : Nat.card (MulAut K₁) = 20 := by
    let : IsCyclic K₁ := inferInstanceAs (IsCyclic (CyclicPrime 25))
    rw [IsCyclic.card_mulAut, hK₁]
    decide +kernel
  have hAut₂ : Nat.card (MulAut K₂) = 480 := by
    change Nat.card (MulAut (Multiplicative (ZMod 5 × ZMod 5))) = 480
    rw [card_mulAut_elementary_plane]
    rfl
  have hA := gWith_order_three_hundred_kernel_family_le K₁ hK₁
  have hB := gWith_order_three_hundred_kernel_family_le K₂ hK₂
  rw [hAut₁] at hA
  rw [hAut₂] at hB
  have ha := hA.trans (Nat.mul_le_mul_right _ g_twelve_le_seven)
  have hb := hB.trans (Nat.mul_le_mul_right _ g_twelve_le_seven)
  calc
    g 300 ≤ ((A ∪ B) ∪ {cls D}).ncard := Set.ncard_le_ncard hsub
      (((classesWith_finite _ _).union (classesWith_finite _ _)).union (Set.finite_singleton _))
    _ ≤ A.ncard + B.ncard + 1 := (Set.ncard_union_le _ _).trans
      (by simpa only [Set.ncard_singleton] using Nat.add_le_add_right (Set.ncard_union_le A B) 1)
    _ ≤ 3584001 := Nat.add_le_add_right (Nat.add_le_add ha hb) 1

/-- info: 'Erdos1160.g_three_hundred_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_le

end Erdos1160
