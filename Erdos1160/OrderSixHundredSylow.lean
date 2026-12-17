module

public import Erdos1160.NormalPrime

import all Erdos1160.OrderFourHundredThirtyTwoSylow

/-!
# The Sylow five action at order 600

A Sylow five subgroup is normal, or there are six conjugates. In the
six-point action, the kernel has order five, ten, or twenty and has a
characteristic subgroup of order five.
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- A group of order 600 has a normal subgroup of order five or twenty-five. -/
theorem order_six_hundred_normal_five_or_twenty_five (G : FiniteGrp.{0})
    (hG : Nat.card G = 600) :
    HasNormalPrime 5 G ∨ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP (Q : Sylow 5 G) : Nat.card Q = 25 ∧ Q.index = 24 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 24) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 24 := (hP P).2 ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 5 G
  have hc : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by
    have h : ∀ d : Fin 25, (d : ℕ) ∣ 24 → (d : ℕ) ≡ 1 [MOD 5] →
        (d : ℕ) = 1 ∨ (d : ℕ) = 6 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Or.inr ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let u := MulAction.toPermHom G (Sylow 5 G)
  let K := sylowActionKernel G 5
  have hNor : Nat.card (Subgroup.normalizer (P : Set G)) = 100 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hK : Nat.card K ∣ 100 := hNor ▸ Subgroup.card_dvd_of_le (sylowActionKernel_le_normalizer P)
  have hKnd : ¬ 25 ∣ Nat.card K :=
    sylow_order_not_dvd_card_action_kernel (a := 2) (fun Q => (hP Q).1) (by rw [hc]; decide)
  have hprod := Subgroup.card_ker_mul_card_range u
  change Nat.card K * Nat.card u.range = Nat.card G at hprod
  rw [hG] at hprod
  have hRd : Nat.card u.range ∣ 600 := ⟨Nat.card K, by simpa [mul_comm] using hprod.symm⟩
  have hRp : Nat.card u.range ∣ 720 := by
    have h := u.range.card_subgroup_dvd_card
    rw [Nat.card_perm, hc] at h
    exact h
  have hRmax : Nat.card u.range ≤ 120 :=
    Nat.le_of_dvd (by decide : 0 < 120) (Nat.dvd_gcd hRd hRp)
  have hKmin : 5 ≤ Nat.card K := by
    by_contra! h
    have hb := Nat.mul_le_mul (show Nat.card K ≤ 4 by omega) hRmax
    rw [hprod] at hb
    omega
  have hKcases : Nat.card K = 5 ∨ Nat.card K = 10 ∨ Nat.card K = 20 := by
    have h : ∀ d : Fin 101, (d : ℕ) ∣ 100 → ¬ 25 ∣ (d : ℕ) → 5 ≤ (d : ℕ) →
        (d : ℕ) = 5 ∨ (d : ℕ) = 10 ∨ (d : ℕ) = 20 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hK)⟩ hK hKnd hKmin
  let R : Sylow 5 K := default
  have hR : Nat.card R = 5 := by
    rw [R.card_eq_multiplicity]
    rcases hKcases with h | h | h <;> rw [h] <;> decide +kernel
  let : (R : Subgroup K).Characteristic := sylowActionKernel_sylow_characteristic R
  exact Or.inl ⟨(R : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hR⟩

end Erdos1160

/--
info: 'Erdos1160.order_six_hundred_normal_five_or_twenty_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_six_hundred_normal_five_or_twenty_five
