module

public import Erdos1160.SylowCore
import all Erdos1160.OrderFourHundredThirtyTwoSylow

/-!
# The Sylow seven action at order forty-nine times a small power of two

There are one or eight Sylow seven subgroups. In the eight-point case,
the action kernel has a characteristic subgroup of order seven.
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- At orders `49 * 2 ^ a` with `a ≤ 5`, a normal subgroup has order seven or forty-nine. -/
theorem exists_normal_seven_or_forty_nine_of_card_two_pow_mul_forty_nine
    {G : Type*} [Group G] [Finite G] {a : ℕ} (ha : a ≤ 5) (hG : Nat.card G = 49 * 2 ^ a) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 7 ∨ Nat.card N = 49) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hnd : ¬ 7 ∣ 2 ^ a := Nat.prime_seven.coprime_iff_not_dvd.mp
    (Nat.Coprime.pow_right a (by decide : Nat.Coprime 7 2))
  have hSylow (Q : Sylow 7 G) : Nat.card Q = 49 ∧ Q.index = 2 ^ a :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 2 ^ a) hG hnd
  have hd : Nat.card (Sylow 7 G) ∣ 2 ^ a := (hSylow P).2 ▸ P.card_dvd_index
  have hle : Nat.card (Sylow 7 G) ≤ 32 :=
    (Nat.le_of_dvd (Nat.pow_pos (by decide : 0 < 2)) hd).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  have hcertificate : ∀ b : Fin 6, ∀ d : Fin 33, d.val ∣ 2 ^ b.val → d.val ≡ 1 [MOD 7] →
      d.val = 1 ∨ d.val = 8 := by
    decide +kernel
  have hcases : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 :=
    hcertificate ⟨a, Nat.lt_succ_of_le ha⟩ ⟨_, Nat.lt_succ_of_le hle⟩ hd (card_sylow_modEq_one 7 G)
  rcases hcases with h1 | h8
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact ⟨P, P.normal_of_subsingleton, Or.inr (hSylow P).1⟩
  let u := MulAction.toPermHom G (Sylow 7 G)
  let K := sylowActionKernel G 7
  let N := Subgroup.normalizer (P : Set G)
  have hNP : Nat.card N * 8 = Nat.card G := by
    have h := N.card_mul_index
    change Nat.card N * (Subgroup.normalizer (P : Set G)).index = _ at h
    rwa [← P.card_eq_index_normalizer, h8] at h
  have hGd : Nat.card G ∣ 1568 := by
    rw [hG]
    exact Nat.mul_dvd_mul (dvd_refl 49) (Nat.pow_dvd_pow 2 ha)
  have hNd : Nat.card N ∣ 196 :=
    (Nat.mul_dvd_mul_iff_right (by decide : 0 < 8)).mp (by rw [hNP]; exact hGd)
  have hKd : Nat.card K ∣ 196 :=
    (Subgroup.card_dvd_of_le (sylowActionKernel_le_normalizer P)).trans hNd
  have hKnd : ¬ 49 ∣ Nat.card K :=
    sylow_order_not_dvd_card_action_kernel (a := 2) (fun Q => (hSylow Q).1)
      (by rw [h8]; decide)
  have hS : Nat.card (Perm (Sylow 7 G)) = 40320 := by
    rw [Nat.card_perm, h8]
    decide +kernel
  have hdiv : Nat.card u.range ∣ 40320 := hS ▸ u.range.card_subgroup_dvd_card
  have hn49 : ¬ 49 ∣ Nat.card u.range :=
    fun h => (by decide : ¬ 49 ∣ 40320) (h.trans hdiv)
  have hmul : Nat.card K * Nat.card u.range = Nat.card G := Subgroup.card_ker_mul_card_range u
  have hK7 : 7 ∣ Nat.card K := by
    by_contra h
    have hc : Nat.Coprime 7 (Nat.card K) := Nat.prime_seven.coprime_iff_not_dvd.mpr h
    have hc49 : Nat.Coprime 49 (Nat.card K) := Nat.Coprime.pow_left 2 hc
    have hmul49 : 49 ∣ Nat.card K * Nat.card u.range := by rw [hmul, hG]; exact dvd_mul_right _ _
    exact hn49 (hc49.dvd_of_dvd_mul_left hmul49)
  have hcheck : ∀ k : Fin 197, k.val ∣ 196 → 7 ∣ k.val → ¬ 49 ∣ k.val →
      k.val = 7 ∨ k.val = 14 ∨ k.val = 28 := by
    decide +kernel
  have hK : Nat.card K = 7 ∨ Nat.card K = 14 ∨ Nat.card K = 28 :=
    hcheck ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hKd)⟩ hKd hK7 hKnd
  let R : Sylow 7 K := default
  have hR : Nat.card R = 7 := by
    rcases hK with h | h | h
    · exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 1) h (by decide)).1
    · exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 2) h (by decide)).1
    · exact (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 4) h (by decide)).1
  let : K.Normal := inferInstanceAs (u.ker.Normal)
  let : (R : Subgroup K).Characteristic := sylowActionKernel_sylow_characteristic R
  exact ⟨(R : Subgroup K).map K.subtype, inferInstance, Or.inl
    ((Subgroup.card_map_of_injective K.subtype_injective).trans hR)⟩

/-- Each group of order 784 has a normal subgroup of order seven or forty-nine. -/
theorem exists_normal_seven_or_forty_nine_of_card_seven_hundred_eighty_four
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 784) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 7 ∨ Nat.card N = 49) :=
  exists_normal_seven_or_forty_nine_of_card_two_pow_mul_forty_nine (a := 4) (by decide) hG

/--
info: 'Erdos1160.exists_normal_seven_or_forty_nine_of_card_two_pow_mul_forty_nine' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_seven_or_forty_nine_of_card_two_pow_mul_forty_nine

/--
info: 'Erdos1160.exists_normal_seven_or_forty_nine_of_card_seven_hundred_eighty_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_seven_or_forty_nine_of_card_seven_hundred_eighty_four

end Erdos1160
