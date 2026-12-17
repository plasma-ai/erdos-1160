module

public import Erdos1160.SylowCore

import Erdos1160.External.Burnside.Burnside
import Erdos1160.FourSylowThree
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.Order1440FiveNormalizer
import Mathlib.GroupTheory.Transfer

/-!
# The Sylow-five action at order 1440
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

private theorem order1440_sylow_five_cases [Fact (Nat.Prime 5)] (hG : Nat.card G = 1440) :
    Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 ∨ Nat.card (Sylow 5 G) = 16 ∨
      Nat.card (Sylow 5 G) = 36 ∨ Nat.card (Sylow 5 G) = 96 := by
  let P : Sylow 5 G := default
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 288) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 288 := hP.2 ▸ P.card_dvd_index
  have hc : ∀ d : Fin 289, d.val ∣ 288 → d.val % 5 = 1 →
      d.val = 1 ∨ d.val = 6 ∨ d.val = 16 ∨ d.val = 36 ∨ d.val = 96 := by decide +kernel
  exact hc ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 5 G)

private theorem isSolvable_of_card_dvd_two_hundred_eighty_eight (hG : Nat.card G ∣ 288) :
    Group.IsSolvable G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨c, d, hc, hd, he⟩ := exists_dvd_and_dvd_of_dvd_mul (show Nat.card G ∣ 2 ^ 5 * 3 ^ 2 from hG)
  obtain ⟨a, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hc
  obtain ⟨b, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hd
  exact burnside_solvable he

/-- A group of order dividing 1440 with order coprime to five is solvable. -/
theorem order1440_dvd_isSolvable_of_five_not_dvd (hG : Nat.card G ∣ 1440)
    (h5 : ¬ 5 ∣ Nat.card G) : Group.IsSolvable G := by
  apply isSolvable_of_card_dvd_two_hundred_eighty_eight
  obtain ⟨c, d, hc, hd, he⟩ := exists_dvd_and_dvd_of_dvd_mul (show Nat.card G ∣ 288 * 5 from hG)
  rcases (Nat.dvd_prime Nat.prime_five).mp hd with hd | hd
  · simpa only [he, hd, mul_one] using hc
  · exact (h5 (by rw [he, hd]; exact dvd_mul_left _ _)).elim

/-- For more than one Sylow five subgroup, a radical-free group of order 1440
acts faithfully on its Sylow five subgroups. -/
theorem order1440_sylow_five_action_injective [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1440) (hS : 1 < Nat.card (Sylow 5 G))
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Function.Injective (MulAction.toPermHom G (Sylow 5 G)) := by
  let f := MulAction.toPermHom G (Sylow 5 G)
  have h5 := not_dvd_card_sylow_action_ker_of_card_eq_prime
    (fun P => (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 288) hG (by decide)).1) hS
  have hs := order1440_dvd_isSolvable_of_five_not_dvd (hG ▸ f.ker.card_subgroup_dvd_card) h5
  exact f.ker_eq_bot_iff.mp (hrad f.ker inferInstance hs)

private theorem order1440_normalizer_card_mul_sylow_five [Fact (Nat.Prime 5)] (P : Sylow 5 G) :
    Nat.card (normalizer (P : Set G)) * Nat.card (Sylow 5 G) = Nat.card G := by
  rw [P.card_eq_index_normalizer, Subgroup.card_mul_index]

private theorem order1440_false_of_sixteen_sylow_five [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1440) (hS : Nat.card (Sylow 5 G) = 16)
    (hf : Function.Injective (MulAction.toPermHom G (Sylow 5 G))) : False := by
  classical
  let P : Sylow 5 G := default
  let X := Sylow 5 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let H := normalizer (P : Set G)
  have hH : Nat.card H = 90 := by
    have h := order1440_normalizer_card_mul_sylow_five P
    rw [hS, hG] at h
    change Nat.card H * 16 = 1440 at h
    omega
  have hP : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 288) hG (by decide)).1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (hP.symm ▸ dvd_rfl)
  have hz' : orderOf (z : G) = 5 := (Subgroup.orderOf_coe z).trans hz
  have hzP : zpowers (z : G) = (P : Subgroup G) := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, hz', hP]
  have hfz : orderOf (f z) = 5 := (orderOf_injective f hf (z : G)).trans hz'
  let C := (P : Subgroup G).map f
  have hC : C = zpowers (f z) :=
    (congrArg (Subgroup.map f) hzP.symm).trans (MonoidHom.map_zpowers f _)
  have hfix : Function.fixedPoints (f z) = {P} := by
    ext Q
    change (z : G) • Q = Q ↔ Q = P
    constructor
    · intro h
      have hle : (P : Subgroup G) ≤ normalizer (Q : Set G) := by
        rw [← hzP]
        exact zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp h)
      have he := P.isPGroup'.inf_normalizer_sylow Q
      rw [inf_of_le_left hle] at he
      exact Sylow.ext (P.is_maximal' Q.isPGroup' (he.le.trans inf_le_right))
    · rintro rfl
      exact Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer z.property)
  have hfixcard : Nat.card (Function.fixedPoints (f z)) = 1 := by rw [hfix]; simp
  have hX : Fintype.card X = 16 := Nat.card_eq_fintype_card.symm.trans hS
  have hsupport : (f z).support.card = 15 := by
    rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, Perm.sum_cycleType, hX] at hfixcard
    omega
  have hle : H.map f ≤ normalizer (C : Set (Perm X)) := Subgroup.le_normalizer_map f
  have hd : Nat.card (H.map f) ∣ 3000 := (Subgroup.card_dvd_of_le hle).trans
    (card_normalizer_three_five_cycles_dvd hX C (f z) hC hfz hsupport)
  rw [Subgroup.card_map_of_injective hf, hH] at hd
  exact (by decide : ¬ 90 ∣ 3000) hd

private theorem order1440_false_of_ninety_six_sylow_five [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1440) (hS : Nat.card (Sylow 5 G) = 96)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) : False := by
  let P : Sylow 5 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 288) hG (by decide)
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hN : Nat.card (normalizer (P : Set G)) = 15 := by
    have h := order1440_normalizer_card_mul_sylow_five P
    rw [hS, hG] at h
    omega
  have hcentral : normalizer (P : Set G) ≤ centralizer (P : Set G) :=
    prime_sylow_normalizer_le_centralizer_of_coprime P hP (by rw [hN]; decide)
  let K := (MonoidHom.transferSylow P hcentral).ker
  have hK : Nat.card K = 288 :=
    (MonoidHom.ker_transferSylow_isComplement' P hcentral).index_eq_card.symm.trans hi
  have hb := hrad K inferInstance (isSolvable_of_card_dvd_two_hundred_eighty_eight hK.dvd)
  rw [hb, Subgroup.card_bot] at hK
  contradiction

/-- A radical-free group of order 1440 has exactly thirty-six Sylow five subgroups. -/
theorem order1440_radical_free_card_sylow_five [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1440) (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card (Sylow 5 G) = 36 := by
  rcases order1440_sylow_five_cases hG with h | h | h | h | h
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let P : Sylow 5 G := default
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hP : Nat.card P = 5 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 288) hG (by decide)).1
    have hb := hrad P P.normal_of_subsingleton inferInstance
    rw [hb, Subgroup.card_bot] at hP
    contradiction
  · have hf := order1440_sylow_five_action_injective hG (by rw [h]; decide) hrad
    have hle := Nat.card_le_card_of_injective _ hf
    rw [hG, Nat.card_perm, h] at hle
    exact ((by decide : ¬ 1440 ≤ (6 : ℕ).factorial) hle).elim
  · exact (order1440_false_of_sixteen_sylow_five hG h
      (order1440_sylow_five_action_injective hG (by rw [h]; decide) hrad)).elim
  · exact h
  · exact (order1440_false_of_ninety_six_sylow_five hG h hrad).elim

/-- The Sylow-five normalizers in a radical-free group of order 1440 have order forty. -/
theorem order1440_radical_free_card_normalizer_five [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1440) (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (P : Sylow 5 G) : Nat.card (normalizer (P : Set G)) = 40 := by
  have h := order1440_normalizer_card_mul_sylow_five P
  rw [order1440_radical_free_card_sylow_five hG hrad, hG] at h
  omega

end Erdos1160

/-- info: 'Erdos1160.order1440_radical_free_card_sylow_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1440_radical_free_card_sylow_five

/-- info: 'Erdos1160.order1440_radical_free_card_normalizer_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1440_radical_free_card_normalizer_five
