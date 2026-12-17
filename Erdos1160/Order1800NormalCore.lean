module

public import Erdos1160.SylowCore

import Erdos1160.OrderOneHundredEightyPermutationImage
import Erdos1160.OrderOneHundredFiftySplit
import Erdos1160.OrderThirty
import Erdos1160.OrderThreeHundredSylow

/-!
# Normal five subgroups from index six at order 1800

The index-six action has a small list of possible kernel orders.
Surviving kernel orders carry a characteristic subgroup of order
five or twenty-five.
-/

@[expose] public section

open Equiv

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

private theorem card_five_subgroup_cases [Fact (Nat.Prime 5)] (hG : Nat.card G ∣ 1800)
    (H : Subgroup G) (hH : IsPGroup 5 H) :
    Nat.card H = 1 ∨ Nat.card H = 5 ∨ Nat.card H = 25 := by
  obtain ⟨a, ha⟩ := hH.exists_card_eq
  have hd : 5 ^ a ∣ 1800 := by
    rw [← ha]
    exact H.card_subgroup_dvd_card.trans hG
  have halim := (Nat.prime_five.pow_dvd_iff_le_factorization (by decide : (1800 : ℕ) ≠ 0)).mp hd
  have ha2 : a ≤ 2 := halim.trans_eq (by decide +kernel)
  interval_cases a
  · exact Or.inl (ha.trans (by decide))
  · exact Or.inr (Or.inl (ha.trans (by decide)))
  · exact Or.inr (Or.inr (ha.trans (by decide)))

private theorem exists_characteristic_five_or_twenty_five [Fact (Nat.Prime 5)]
    (hG : Nat.card G ∣ 1800)
    (h : ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 5 ∨ Nat.card N = 25)) :
    ∃ N : Subgroup G, N.Characteristic ∧ (Nat.card N = 5 ∨ Nat.card N = 25) := by
  classical
  by_cases h25 : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25
  · obtain ⟨N, hNn, hN⟩ := h25
    have hp : IsPGroup 5 N := IsPGroup.of_card (n := 2) hN
    obtain ⟨P, hNP⟩ := hp.exists_le_sylow
    have hle : Nat.card N ≤ Nat.card P := Subgroup.card_le_of_le hNP
    have hP := card_five_subgroup_cases hG (P : Subgroup G) P.isPGroup'
    have hEq : (P : Subgroup G) = N :=
      (Subgroup.eq_of_le_of_card_ge hNP (by omega)).symm
    have hPn : (P : Subgroup G).Normal := hEq.symm ▸ hNn
    exact ⟨P, P.characteristic_of_normal hPn, Or.inr (hEq.symm ▸ hN)⟩
  obtain ⟨N, hNn, hN⟩ := h
  have hN5 : Nat.card N = 5 := hN.resolve_right fun hN25 => h25 ⟨N, hNn, hN25⟩
  have hNchar : N.Characteristic := by
    apply Subgroup.characteristic_iff_map_eq.mpr
    intro e
    let M := N.map e.toMonoidHom
    have hM : Nat.card M = 5 := (Subgroup.card_map_of_injective e.injective).trans hN5
    let : N.Normal := hNn
    let : M.Normal := MulEquiv.normal_map_iff.mpr hNn
    have hP : IsPGroup 5 N := IsPGroup.of_card (n := 1) hN5
    have hQ : IsPGroup 5 M := IsPGroup.of_card (n := 1) hM
    let J := N ⊔ M
    have hJp : IsPGroup 5 J := hP.to_sup_of_normal_left hQ
    have hJle : Nat.card N ≤ Nat.card J := Subgroup.card_le_of_le le_sup_left
    have hJne : Nat.card J ≠ 25 := fun hJ => h25 ⟨J, inferInstance, hJ⟩
    have hJ := card_five_subgroup_cases hG J hJp
    have hJ5 : Nat.card J = 5 := by omega
    have hMJ : M = J := Subgroup.eq_of_le_of_card_ge le_sup_right (hJ5.trans hM.symm).le
    have hNJ : N = J := Subgroup.eq_of_le_of_card_ge le_sup_left (hJ5.trans hN5.symm).le
    exact hMJ.trans hNJ.symm
  exact ⟨N, hNchar, Or.inl hN5⟩

/-- A normal subgroup of an order-1800 group lifts a normal subgroup of
order five or twenty-five to the ambient group. -/
theorem order1800_lift_normal_five_or_twenty_five (hG : Nat.card G = 1800)
    (K : Subgroup G) [K.Normal]
    (h : ∃ N : Subgroup K, N.Normal ∧ (Nat.card N = 5 ∨ Nat.card N = 25)) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 5 ∨ Nat.card N = 25) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨N, hNchar, hN⟩ := exists_characteristic_five_or_twenty_five
    (hG ▸ K.card_subgroup_dvd_card) h
  let : N.Characteristic := hNchar
  exact ⟨N.map K.subtype, inferInstance, (Subgroup.card_subtype K N).symm ▸ hN⟩

private theorem exists_normal_five_or_twenty_five_of_small_five_index
    [Fact (Nat.Prime 5)] {a q : ℕ} (ha : a = 1 ∨ a = 2) (hq : 0 < q) (hq4 : q ≤ 4)
    (hG : Nat.card G = 5 ^ a * q) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 5 ∨ Nat.card N = 25) := by
  classical
  let P : Sylow 5 G := default
  have hq5 : ¬ 5 ∣ q := fun hd => by
    have := Nat.le_of_dvd hq hd
    omega
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hG hq5
  have hle := Nat.le_of_dvd hq (hi ▸ P.card_dvd_index)
  have hm := card_sylow_modEq_one 5 G
  change Nat.card (Sylow 5 G) % 5 = 1 at hm
  have hc : Nat.card (Sylow 5 G) = 1 := by omega
  let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
  refine ⟨P, P.normal_of_subsingleton, ?_⟩
  rcases ha with ha | ha
  · exact Or.inl (hP.trans (by rw [ha]; decide))
  · exact Or.inr (hP.trans (by rw [ha]; decide))

/-- Any subgroup of index six in an order-1800 group gives a normal
subgroup of order five or twenty-five via the kernel of its coset action. -/
theorem order1800_normal_five_or_twenty_five_of_index_six
    (hG : Nat.card G = 1800) (H : Subgroup G) (hH : H.index = 6) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 5 ∨ Nat.card N = 25) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let K := H.normalCore
  have hHcard : Nat.card H = 300 := by
    have h := H.card_mul_index
    rw [hH, hG] at h
    omega
  have hKdvd : Nat.card K ∣ 300 := hHcard ▸ Subgroup.card_dvd_of_le H.normalCore_le
  have hquot : Nat.card (G ⧸ K) = 1800 / Nat.card K := by
    rw [← K.index_eq_card, K.index_eq_card_div, hG]
  have hqdvd : 1800 / Nat.card K ∣ 720 := by
    rw [← hquot]
    exact (show H.index.factorial = 720 by rw [hH]; decide) ▸
      card_core_quotient_dvd_factorial H
  have hKne : Nat.card K ≠ 60 := by
    intro hK
    let e : (G ⧸ H) ≃ Fin 6 :=
      (Finite.equivFin (G ⧸ H)).trans (finCongr (H.index_eq_card.symm.trans hH))
    let f := e.permCongrHom.toMonoidHom.comp (coreQuotientAction H)
    have hf : Function.Injective f :=
      e.permCongrHom.injective.comp (coreQuotientAction_injective H)
    have hR : Nat.card f.range = 30 := by
      rw [← Nat.card_congr (MonoidHom.ofInjective hf).toEquiv, hquot, hK]
    have hc := (mulEquiv_alternating_five_of_perm_six_image f.range
      (Or.inr (Or.inr (Or.inr hR)))).1
    omega
  have hcert : ∀ d : Fin 301, (d : ℕ) ∣ 300 → 1800 / (d : ℕ) ∣ 720 → (d : ℕ) ≠ 60 →
      (∃ a : Fin 3, 0 < (a : ℕ) ∧
        ∃ q : Fin 5, 0 < (q : ℕ) ∧ (d : ℕ) = 5 ^ (a : ℕ) * (q : ℕ)) ∨
        (d : ℕ) = 30 ∨ (d : ℕ) = 150 ∨ (d : ℕ) = 300 := by
    decide +kernel
  have hKle := Nat.le_of_dvd (by decide : 0 < 300) hKdvd
  have hcases := hcert ⟨Nat.card K, Nat.lt_succ_of_le hKle⟩ hKdvd hqdvd hKne
  apply order1800_lift_normal_five_or_twenty_five hG K
  rcases hcases with ⟨a, ha, q, hq, he⟩ | hK | hK | hK
  · have ha3 := a.isLt
    have hq5 := q.isLt
    exact exists_normal_five_or_twenty_five_of_small_five_index
      (by omega : (a : ℕ) = 1 ∨ (a : ℕ) = 2) hq (by omega) he
  · obtain ⟨N, hNn, hN⟩ := exists_normal_five_of_card_thirty hK
    exact ⟨N, hNn, Or.inl hN⟩
  · obtain ⟨N, hNn, hN⟩ := exists_normal_twenty_five_of_card_one_hundred_fifty hK
    exact ⟨N, hNn, Or.inr hN⟩
  · rcases order_three_hundred_sylow_five_cases hK with ⟨N, hNn, hN⟩ | ⟨N, hNn, hN, _⟩
    · exact ⟨N, hNn, Or.inr hN⟩
    · exact ⟨N, hNn, Or.inl hN⟩

end Erdos1160

/-- info: 'Erdos1160.order1800_normal_five_or_twenty_five_of_index_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1800_normal_five_or_twenty_five_of_index_six
