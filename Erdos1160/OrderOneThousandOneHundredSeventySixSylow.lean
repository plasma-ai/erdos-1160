module

public import Erdos1160.SylowCore

import all Erdos1160.OrderFourHundredThirtyTwoSylow

/-!
# The Sylow seven action at order 1176

There are one or eight Sylow seven subgroups. In the eight-point action,
the kernel has order seven or twenty-one and its unique Sylow seven
subgroup is normal in the original group.
-/

@[expose] public section

namespace Erdos1160

open Equiv

/-- A group of order 1176 has a normal subgroup of order seven or forty-nine. -/
theorem exists_normal_seven_or_forty_nine_of_card_one_thousand_one_hundred_seventy_six
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 1176) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 7 ∨ Nat.card N = 49) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hSylow (Q : Sylow 7 G) : Nat.card Q = 49 ∧ Q.index = 24 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 24) hG (by decide)
  have hd : Nat.card (Sylow 7 G) ∣ 24 := (hSylow P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 25, d.val ∣ 24 → d.val ≡ 1 [MOD 7] → d.val = 1 ∨ d.val = 8 := by
    decide +kernel
  have hcases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 7 G)
  rcases hcases with h1 | h8
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact ⟨P, P.normal_of_subsingleton, Or.inr (hSylow P).1⟩
  let f := MulAction.toPermHom G (Sylow 7 G)
  let K := sylowActionKernel G 7
  let N := Subgroup.normalizer (P : Set G)
  have hN : Nat.card N = 147 := by
    have h := N.card_mul_index
    have hi : N.index = 8 := P.card_eq_index_normalizer.symm.trans h8
    rw [hi, hG] at h
    omega
  have hKd : Nat.card K ∣ 147 :=
    hN ▸ Subgroup.card_dvd_of_le (sylowActionKernel_le_normalizer P)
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
    have hmul49 : 49 ∣ Nat.card K * Nat.card f.range := by rw [hmul, hG]; decide
    exact hRnot (hc49.dvd_of_dvd_mul_left hmul49)
  have hcheck : ∀ k : Fin 148, k.val ∣ 147 → 7 ∣ k.val → ¬ 49 ∣ k.val →
      k.val = 7 ∨ k.val = 21 := by
    decide +kernel
  have hK : Nat.card K = 7 ∨ Nat.card K = 21 :=
    hcheck ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hKd)⟩ hKd hK7 hKnd
  let R : Sylow 7 K := default
  have hR : Nat.card R = 7 := by
    rcases hK with h | h
    · exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 1) h (by decide)).1
    · exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 3) h (by decide)).1
  let : K.Normal := inferInstanceAs (f.ker.Normal)
  let : (R : Subgroup K).Characteristic := sylowActionKernel_sylow_characteristic R
  exact ⟨(R : Subgroup K).map K.subtype, inferInstance, Or.inl
    ((Subgroup.card_map_of_injective K.subtype_injective).trans hR)⟩

/--
info: 'Erdos1160.exists_normal_seven_or_forty_nine_of_card_one_thousand_one_hundred_seventy_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_seven_or_forty_nine_of_card_one_thousand_one_hundred_seventy_six

end Erdos1160
