module

public import Erdos1160.SylowCore

import all Erdos1160.OrderFourHundredThirtyTwoSylow

/-!
# The eight-point Sylow seven action

When there are eight Sylow seven subgroups of order forty-nine, the
Sylow action kernel has a unique Sylow subgroup of order seven.
-/

@[expose] public section

namespace Erdos1160

open Equiv

/-- If one and eight are the only possible Sylow counts, a normal subgroup
has order seven or forty-nine. -/
theorem exists_normal_seven_or_forty_nine_of_sylow_counts
    {G : Type*} [Group G] [Finite G] {m : ℕ} (hG : Nat.card G = 49 * m) (hnd : ¬ 7 ∣ m)
    (hcount : ∀ d : ℕ, d ∣ m → d ≡ 1 [MOD 7] → d = 1 ∨ d = 8) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 7 ∨ Nat.card N = 49) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hSylow (Q : Sylow 7 G) : Nat.card Q = 49 ∧ Q.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := m) hG hnd
  have hd : Nat.card (Sylow 7 G) ∣ m := (hSylow P).2 ▸ P.card_dvd_index
  rcases hcount _ hd (card_sylow_modEq_one 7 G) with h1 | h8
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact ⟨P, P.normal_of_subsingleton, Or.inr (hSylow P).1⟩
  let f := MulAction.toPermHom G (Sylow 7 G)
  let K := sylowActionKernel G 7
  have hKnd : ¬ 49 ∣ Nat.card K :=
    sylow_order_not_dvd_card_action_kernel (a := 2) (fun Q => (hSylow Q).1)
      (by rw [h8]; decide)
  have hS : Nat.card (Perm (Sylow 7 G)) = 40320 := by
    rw [Nat.card_perm, h8]
    decide +kernel
  have hdiv : Nat.card f.range ∣ 40320 := hS ▸ f.range.card_subgroup_dvd_card
  have hRnot : ¬ 49 ∣ Nat.card f.range :=
    fun h => (by decide : ¬ 49 ∣ 40320) (h.trans hdiv)
  have hmul : Nat.card K * Nat.card f.range = Nat.card G := Subgroup.card_ker_mul_card_range f
  have hK7 : 7 ∣ Nat.card K := by
    by_contra h
    have hc : Nat.Coprime 7 (Nat.card K) := Nat.prime_seven.coprime_iff_not_dvd.mpr h
    have hc49 : Nat.Coprime 49 (Nat.card K) := Nat.Coprime.pow_left 2 hc
    have hmul49 : 49 ∣ Nat.card K * Nat.card f.range := by
      rw [hmul, hG]
      exact dvd_mul_right _ _
    exact hRnot (hc49.dvd_of_dvd_mul_left hmul49)
  let R : Sylow 7 K := default
  have hKpos : Nat.card K ≠ 0 := Nat.card_pos.ne'
  have he : (Nat.card K).factorization 7 = 1 := by
    have hrel (a : ℕ) : 7 ^ a ∣ Nat.card K ↔ a ≤ (Nat.card K).factorization 7 :=
      Nat.prime_seven.pow_dvd_iff_le_factorization hKpos
    have hone : 1 ≤ (Nat.card K).factorization 7 := (hrel 1).mp hK7
    have htwo : ¬ 2 ≤ (Nat.card K).factorization 7 := fun h => hKnd ((hrel 2).mpr h)
    omega
  have hR : Nat.card R = 7 := by rw [R.card_eq_multiplicity, he, pow_one]
  let : K.Normal := inferInstanceAs (f.ker.Normal)
  let : (R : Subgroup K).Characteristic := sylowActionKernel_sylow_characteristic R
  exact ⟨(R : Subgroup K).map K.subtype, inferInstance, Or.inl
    ((Subgroup.card_map_of_injective K.subtype_injective).trans hR)⟩

/--
info: 'Erdos1160.exists_normal_seven_or_forty_nine_of_sylow_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_seven_or_forty_nine_of_sylow_counts

end Erdos1160
