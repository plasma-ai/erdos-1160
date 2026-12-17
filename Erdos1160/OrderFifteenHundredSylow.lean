module

public import Erdos1160.SylowCore

import all Erdos1160.OrderFourHundredThirtyTwoSylow

/-!
# The Sylow five action at order 1500

A Sylow five subgroup is normal, or there are six conjugates. In the
six-point action, the kernel has order twenty-five or fifty. Its
characteristic Sylow five subgroup is normal in the original group.
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- Every group of order 1500 has a normal subgroup of order 25 or 125. -/
theorem order1500_normal_twenty_five_or_one_twenty_five {G : Type*}
    [Group G] [Finite G] (hG : Nat.card G = 1500) :
    (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25) ∨
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 125 := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP (Q : Sylow 5 G) : Nat.card Q = 125 ∧ Q.index = 12 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 3) (k := 12) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 12 := (hP P).2 ▸ P.card_dvd_index
  have hcount : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by
    have h : ∀ d : Fin 13, (d : ℕ) ∣ 12 → (d : ℕ) ≡ 1 [MOD 5] →
        (d : ℕ) = 1 ∨ (d : ℕ) = 6 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 5 G)
  rcases hcount with h1 | h6
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact Or.inr ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let f := MulAction.toPermHom G (Sylow 5 G)
  let K := sylowActionKernel G 5
  have hN : Nat.card (Subgroup.normalizer (P : Set G)) = 250 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, h6, hG] at h
    omega
  have hKdvd : Nat.card K ∣ 250 :=
    hN ▸ Subgroup.card_dvd_of_le (sylowActionKernel_le_normalizer P)
  have hKnd : ¬ 125 ∣ Nat.card K :=
    sylow_order_not_dvd_card_action_kernel (a := 3) (fun Q => (hP Q).1) (by rw [h6]; decide)
  have hprod := Subgroup.card_ker_mul_card_range f
  change Nat.card K * Nat.card f.range = Nat.card G at hprod
  rw [hG] at hprod
  have hRdvd : Nat.card f.range ∣ 1500 := ⟨Nat.card K, by simpa [mul_comm] using hprod.symm⟩
  have hRperm : Nat.card f.range ∣ 720 := by
    have h := f.range.card_subgroup_dvd_card
    rw [Nat.card_perm, h6] at h
    exact h
  have hRmax : Nat.card f.range ≤ 60 :=
    Nat.le_of_dvd (by decide : 0 < 60) (Nat.dvd_gcd hRdvd hRperm)
  have hKmin : 25 ≤ Nat.card K := by
    by_contra! h
    have hb := Nat.mul_le_mul (show Nat.card K ≤ 24 by omega) hRmax
    rw [hprod] at hb
    omega
  have hKcases : Nat.card K = 25 ∨ Nat.card K = 50 := by
    have h : ∀ d : Fin 251, (d : ℕ) ∣ 250 → ¬ 125 ∣ (d : ℕ) → 25 ≤ (d : ℕ) →
        (d : ℕ) = 25 ∨ (d : ℕ) = 50 := by decide +kernel
    exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hKdvd)⟩ hKdvd hKnd hKmin
  let R : Sylow 5 K := default
  have hR : Nat.card R = 25 := by
    rw [R.card_eq_multiplicity]
    rcases hKcases with h | h <;> rw [h] <;> decide +kernel
  let : (R : Subgroup K).Characteristic := sylowActionKernel_sylow_characteristic R
  exact Or.inl ⟨(R : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hR⟩

end Erdos1160

/--
info: 'Erdos1160.order1500_normal_twenty_five_or_one_twenty_five' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1500_normal_twenty_five_or_one_twenty_five
