module

public import Erdos1160.NormalPrime

import all Erdos1160.OrderFourHundredThirtyTwoSylow
import Erdos1160.OrderOneHundredSixtyEightNormalizer
import all Erdos1160.OrderTwoHundredSixteenSylow

/-!
# The Sylow seven action at order 1008

The eight-point action gives a normal subgroup of order three or nine.
For thirty-six points, the action is faithful or its kernel is normal
of order two or four.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem normal_three_or_nine_of_order_one_thousand_eight_sylow_seven_eq_eight
    (G : FiniteGrp.{0}) (hG : Nat.card G = 1008) (hc : Nat.card (Sylow 7 G) = 8) :
    HasNormalThree G ∨ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 7 G := default
  have hcard (Q : Sylow 7 G) : Nat.card Q = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 144) hG (by decide)).1
  let u := MulAction.toPermHom G (Sylow 7 G)
  let K := sylowActionKernel G 7
  let L := Subgroup.normalizer (P : Set G)
  let : K.Normal := inferInstanceAs (u.ker.Normal)
  have hKL : K ≤ L := sylowActionKernel_le_normalizer P
  have hL : Nat.card L = 126 := by
    have h := L.card_mul_index
    change Nat.card L * (Subgroup.normalizer (P : Set G)).index = Nat.card G at h
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hKd : Nat.card K ∣ 126 := hL ▸ Subgroup.card_dvd_of_le hKL
  have hKnd : ¬ 7 ∣ Nat.card K :=
    sylow_order_not_dvd_card_action_kernel (a := 1) hcard (by rw [hc]; decide)
  let e : Sylow 7 G ≃ Fin 8 := (Finite.equivFin (Sylow 7 G)).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hker : f.ker = K := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  let C := (P : Subgroup G).map f
  have hCd : Nat.card C ∣ 7 := hcard P ▸ Subgroup.card_map_dvd (H := (P : Subgroup G)) f
  have hC : Nat.card C = 7 := by
    refine ((Nat.dvd_prime Nat.prime_seven).mp hCd).resolve_left ?_
    intro h
    have hPK : (P : Subgroup G) ≤ f.ker := by
      change (P : Subgroup G) ≤ (⊥ : Subgroup (Perm (Fin 8))).comap f
      exact Subgroup.map_le_iff_le_comap.mp (C.eq_bot_of_card_eq h).le
    exact hKnd (hcard P ▸ Subgroup.card_dvd_of_le (hker ▸ hPK))
  have hnorm : L.map f ≤ Subgroup.normalizer (C : Set (Perm (Fin 8))) :=
    Subgroup.le_normalizer_map f
  have hbound : Nat.card (L.map f) ≤ 42 :=
    (Subgroup.card_le_of_le hnorm).trans (card_normalizer_order_seven_perm_eight_le C hC)
  have hprod : Nat.card K * Nat.card (L.map f) = 126 := by
    have h := Subgroup.card_ker_mul_card_range (f.comp L.subtype)
    rw [MonoidHom.range_comp, Subgroup.range_subtype] at h
    change Nat.card (f.ker.subgroupOf L) * Nat.card (L.map f) = Nat.card L at h
    rwa [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKL).toEquiv, hL] at h
  have hsmall : 3 ≤ Nat.card K := by
    by_contra! h
    have hmul := Nat.mul_le_mul (show Nat.card K ≤ 2 by omega) hbound
    rw [hprod] at hmul
    omega
  have hKcases : Nat.card K = 3 ∨ Nat.card K = 6 ∨ Nat.card K = 9 ∨ Nat.card K = 18 := by
    have h : ∀ d : Fin 127, (d : ℕ) ∣ 126 → ¬ 7 ∣ (d : ℕ) → 3 ≤ (d : ℕ) →
        (d : ℕ) = 3 ∨ (d : ℕ) = 6 ∨ (d : ℕ) = 9 ∨ (d : ℕ) = 18 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hKd)⟩ hKd hKnd hsmall
  rcases hKcases with hK | hK | hK | hK
  · exact Or.inl ⟨K, inferInstance, hK⟩
  · obtain ⟨N, hn, hN, _⟩ := normal_three_power_in_normal_subgroup K
      (a := 1) (k := 2) hK (Or.inr rfl)
    exact Or.inl ⟨N, hn, hN⟩
  · exact Or.inr ⟨K, inferInstance, hK⟩
  · obtain ⟨N, hn, hN, _⟩ := normal_three_power_in_normal_subgroup K
      (a := 2) (k := 2) hK (Or.inr rfl)
    exact Or.inr ⟨N, hn, hN⟩

/-- A group of order 1008 has one of the listed small normal subgroups or
a faithful action on its thirty-six Sylow seven subgroups. -/
theorem order_one_thousand_eight_sylow_seven_cases (G : FiniteGrp.{0})
    (hG : Nat.card G = 1008) :
    HasNormalPrime 7 G ∨ HasNormalThree G ∨
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) ∨ HasNormalPrime 2 G ∨
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) ∨
      (Nat.card (Sylow 7 G) = 36 ∧ (MulAction.toPermHom G (Sylow 7 G)).ker = ⊥) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hcard (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = 144 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 144) hG (by decide)
  have hd : Nat.card (Sylow 7 G) ∣ 144 := (hcard P).2 ▸ P.card_dvd_index
  have hc : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨
      Nat.card (Sylow 7 G) = 36 := by
    have h : ∀ d : Fin 145, (d : ℕ) ∣ 144 → (d : ℕ) ≡ 1 [MOD 7] →
        (d : ℕ) = 1 ∨ (d : ℕ) = 8 ∨ (d : ℕ) = 36 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 7 G)
  rcases hc with hc | hc | hc
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hcard P).1⟩
  · rcases normal_three_or_nine_of_order_one_thousand_eight_sylow_seven_eq_eight G hG hc with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  let u := MulAction.toPermHom G (Sylow 7 G)
  let K := sylowActionKernel G 7
  let : K.Normal := inferInstanceAs (u.ker.Normal)
  have hNor : Nat.card (Subgroup.normalizer (P : Set G)) = 28 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hKd : Nat.card K ∣ 28 := hNor ▸ Subgroup.card_dvd_of_le (sylowActionKernel_le_normalizer P)
  have hKnd : ¬ 7 ∣ Nat.card K :=
    sylow_order_not_dvd_card_action_kernel (a := 1) (fun Q => (hcard Q).1) (by rw [hc]; decide)
  have hKcases : Nat.card K = 1 ∨ Nat.card K = 2 ∨ Nat.card K = 4 := by
    have h : ∀ d : Fin 29, (d : ℕ) ∣ 28 → ¬ 7 ∣ (d : ℕ) →
        (d : ℕ) = 1 ∨ (d : ℕ) = 2 ∨ (d : ℕ) = 4 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hKd)⟩ hKd hKnd
  refine Or.inr (Or.inr (Or.inr ?_))
  rcases hKcases with hK | hK | hK
  · exact Or.inr (Or.inr ⟨hc, K.eq_bot_of_card_eq hK⟩)
  · exact Or.inl ⟨K, inferInstance, hK⟩
  · exact Or.inr (Or.inl ⟨K, inferInstance, hK⟩)

end Erdos1160

/--
info: 'Erdos1160.order_one_thousand_eight_sylow_seven_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_one_thousand_eight_sylow_seven_cases
