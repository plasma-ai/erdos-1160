module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.SemidirectProduct
import Erdos1160.CoprimeCommutatorSplit
import Erdos1160.OrderFortyEightNormalTwoSubgroup
import Erdos1160.OrderNineInvariantLine
import Erdos1160.SelfCentralizingOddHall

/-!
# A normal subgroup of order nine at order four hundred thirty-two

With no normal subgroup of order three, the order-nine subgroup has
exponent three. A normal two-subgroup of the quotient supplies a
coprime commutator, and the Frattini argument gives a complement.
-/

@[expose] public section

namespace Erdos1160

open scoped commutatorElement

universe u

private theorem cube_eq_one_of_normal_order_nine {G : Type u} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 9)
    (hno : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 3) :
    ∀ x : K, x ^ 3 = 1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : CommGroup K := IsPGroup.commGroupOfCardEqPrimeSq (p := 3) hK
  let T := (powMonoidHom 3 : K →* K).ker
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 (by rw [hK]; decide)
  have hxT : x ∈ T := by
    change x ^ 3 = 1
    rw [← hx, pow_orderOf_eq_one]
  have hxne : x ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hx
    omega
  let : Nontrivial T := ⟨⟨x, hxT⟩, 1, fun h => hxne (congrArg Subtype.val h)⟩
  have hTlo : 1 < Nat.card T := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hTd : Nat.card T ∣ 3 ^ 2 := by
    change Nat.card T ∣ 9
    exact hK ▸ T.card_subgroup_dvd_card
  obtain ⟨j, hj, hT⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hTd
  have hTc : Nat.card T = 9 := by
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [hT, pow_zero] at hTlo
      omega
    · let : T.Characteristic := Subgroup.characteristic_iff_le_comap.mpr fun f y hy => by
        change f y ^ 3 = 1
        change y ^ 3 = 1 at hy
        rw [← map_pow, hy, map_one]
      exact (hno ⟨T.map K.subtype, inferInstance,
        (Subgroup.card_map_of_injective K.subtype_injective).trans (hT.trans (pow_one 3))⟩).elim
    · exact hT
  have htop : T = ⊤ := T.eq_top_of_card_eq (hTc.trans hK.symm)
  intro y
  change y ∈ T
  rw [htop]
  exact Subgroup.mem_top y

/-- In order 432, a normal subgroup of order nine complements a subgroup
of order forty-eight if there is no normal subgroup of order three. -/
theorem order_four_hundred_thirty_two_split_of_normal_nine {G : Type u} [Group G] [Finite G]
    (hG : Nat.card G = 432) (K : Subgroup G) [K.Normal] (hK : Nat.card K = 9)
    (hno : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 3) :
    (∀ x : K, x ^ 3 = 1) ∧ ∃ Q : Subgroup G, Nat.card Q = 48 ∧
      ∃ φ : Q →* MulAut K, Nonempty (G ≃* K ⋊[φ] Q) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsMulCommutative K := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hK
  have hpow := cube_eq_one_of_normal_order_nine K hK hno
  have hqcard : Nat.card (G ⧸ K) = 48 := by
    have he := K.card_mul_index
    rw [K.index_eq_card, hK, hG] at he
    omega
  obtain ⟨M, hMn, hM⟩ := exists_normal_eight_or_sixteen_of_card_forty_eight hqcard
  let : M.Normal := hMn
  let H := M.comap (QuotientGroup.mk' K)
  let : H.Normal := hMn.comap _
  have hKH : K ≤ H := by
    intro x hx
    change QuotientGroup.mk' K x ∈ M
    have he : QuotientGroup.mk' K x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [he]
    exact M.one_mem
  have hMindex : M.index = 6 ∨ M.index = 3 := by
    have he := M.card_mul_index
    rw [hqcard] at he
    rcases hM with h | h <;> rw [h] at he <;> omega
  have hHindex : H.index = 6 ∨ H.index = 3 := by
    rw [show H.index = M.index from M.index_comap_of_surjective (QuotientGroup.mk'_surjective K)]
    exact hMindex
  have hH : Nat.card H = 72 ∨ Nat.card H = 144 := by
    have he := H.card_mul_index
    rw [hG] at he
    rcases hHindex with h | h <;> rw [h] at he <;> omega
  let P : Sylow 2 H := Classical.choice inferInstance
  have hP : (Nat.card P = 8 ∨ Nat.card P = 16) ∧ 9 * Nat.card P = Nat.card H := by
    rcases hH with h | h
    · have hp : Nat.card P = 8 :=
        (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 9) h (by decide)).1
      exact ⟨Or.inl hp, by rw [hp, h]⟩
    · have hp : Nat.card P = 16 :=
        (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 9) h (by decide)).1
      exact ⟨Or.inr hp, by rw [hp, h]⟩
  let R := (P : Subgroup H).map H.subtype
  have hR : Nat.card R = Nat.card P := Subgroup.card_map_of_injective H.subtype_injective
  have hcop : Nat.Coprime (Nat.card K) (Nat.card R) := by
    rw [hK, hR]
    rcases hP.1 with h | h <;> rw [h] <;> decide
  have hKR : K ⊔ R = H := by
    let K' := K.subgroupOf H
    have hK' : Nat.card K' = 9 := (Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe hKH).toEquiv).trans hK
    have hc : K'.IsComplement' (P : Subgroup H) :=
      Subgroup.isComplement'_of_coprime (by rw [hK']; exact hP.2) (by rwa [hK', ← hK, ← hR])
    have he := congrArg (fun S : Subgroup H => S.map H.subtype) hc.sup_eq_top
    rw [Subgroup.map_sup, show K'.map H.subtype = K by
      rw [Subgroup.subgroupOf_map_subtype, inf_of_le_left hKH], Subgroup.map_top, Subgroup.range_subtype] at he
    exact he
  let D := ⁅H, K⁆
  have hDne : D ≠ ⊥ := by
    intro hD
    let a := MulAut.conjNormal (H := K)
    have hkill : H ≤ a.ker := by
      change H ≤ (MulAut.conjNormal (H := K)).ker
      rw [conjNormal_ker_eq_centralizer K]
      exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp hD
    let b := QuotientGroup.lift H a hkill
    have hquot : Nat.card (G ⧸ H) = 3 ∨ Nat.card (G ⧸ H) = 6 := by
      rw [← H.index_eq_card]
      exact hHindex.symm
    obtain ⟨L, hL, hLinv⟩ := exists_invariant_three_of_action_of_card_three_or_six hK hpow hquot b
    let T := L.map K.subtype
    have hTnormal : T.Normal := ⟨fun x hx g => by
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
      exact ⟨a g y, hLinv (QuotientGroup.mk' H g) y hy, MulAut.conjNormal_apply g y⟩⟩
    exact hno ⟨T, hTnormal, (Subgroup.card_map_of_injective K.subtype_injective).trans hL⟩
  have hDcard : Nat.card D = 9 := by
    have hd : Nat.card D ∣ 3 ^ 2 := by
      change Nat.card D ∣ 9
      exact hK ▸ Subgroup.card_dvd_of_le (Subgroup.commutator_le_right H K)
    obtain ⟨i, hi, hc⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact (hDne (D.eq_bot_of_card_eq (hc.trans (pow_zero 3)))).elim
    · exact (hno ⟨D, inferInstance, hc.trans (pow_one 3)⟩).elim
    · exact hc
  have hD : D = K := Subgroup.eq_of_le_of_card_ge (Subgroup.commutator_le_right H K)
    (hK.trans hDcard.symm).le
  let Q := Subgroup.normalizer (R : Set G)
  have hcomp : K.IsComplement' Q :=
    hD ▸ coprime_commutator_complement_normalizer K H R hKR hcop P.normalizer_sup_eq_top
  have hQ : Nat.card Q = 48 := by
    have he := hcomp.card_mul_card
    rw [hK, hG] at he
    omega
  exact ⟨hpow, Q, hQ, _, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩

end Erdos1160

/--
info: 'Erdos1160.order_four_hundred_thirty_two_split_of_normal_nine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_four_hundred_thirty_two_split_of_normal_nine
