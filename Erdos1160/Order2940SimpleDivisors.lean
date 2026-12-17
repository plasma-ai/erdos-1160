module

import all Erdos1160.Order1260SimpleDivisors
public import Erdos1160.SylowCore
import Mathlib.GroupTheory.IndexNormal

/-!
# The nonsolvable simple divisors of 2940
-/

@[expose] public section

open Subgroup
open scoped IsMulCommutative

namespace Erdos1160

/-- A nonsolvable simple group whose order divides 2940 has order sixty. -/
theorem card_eq_sixty_of_simple_dvd_2940 {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ 2940) : Nat.card G = 60 := by
  classical
  by_cases h49 : 49 ∣ Nat.card G
  swap
  · have test : ∀ n ∈ (2940 : ℕ).divisors, ¬ 49 ∣ n → n ∣ 420 := by decide +kernel
    exact card_eq_sixty_of_simple_dvd_1260 hns
      ((test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) h49).trans (by decide))
  exfalso
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨m, hm⟩ := h49
  have hm60 : m ∣ 60 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 49)).mp (hm ▸ hd)
  have hsize (P : Sylow 7 G) : Nat.card P = 49 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) hm
      (fun h => (by decide : ¬ 7 ∣ 60) (h.trans hm60))
  let P : Sylow 7 G := default
  have hdP : Nat.card (Sylow 7 G) ∣ m := (hsize P).2 ▸ P.card_dvd_index
  have hsd := hdP.trans hm60
  have test : ∀ k ∈ (60 : ℕ).divisors, k ≡ 1 [MOD 7] → k = 1 ∨ k = 15 := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨hsd, by decide⟩) (card_sylow_modEq_one 7 G) with h | hs
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : P.toSubgroup.Normal := P.normal_of_subsingleton
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | ht
    · have hc := (hsize P).1
      change Nat.card P.toSubgroup = 49 at hc
      rw [hb, card_bot] at hc
      omega
    · exact sylow_ne_top_of_not_solvable hns P ht
  let : Nontrivial (Sylow 7 G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨Q, hQP⟩ := exists_ne P
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let N := normalizer (L : Set G)
  have hL : L ≠ ⊥ := by
    intro hb
    let M := normalizer (Q : Set G)
    have hi : M.index = 15 := Q.card_eq_index_normalizer.symm.trans hs
    have hrel : M.relIndex P.toSubgroup ≤ M.index := by
      rw [← relIndex_top_right]
      exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right, hi]; decide)
    rw [← inf_relIndex_left P.toSubgroup M] at hrel
    change (P.toSubgroup ⊓ normalizer (Q : Set G)).relIndex P.toSubgroup ≤ M.index at hrel
    rw [P.isPGroup'.inf_normalizer_sylow Q, show P.toSubgroup ⊓ Q.toSubgroup = ⊥ from hb,
      relIndex_bot_left, (hsize P).1, hi] at hrel
    omega
  have hPnot : P.toSubgroup ≠ ⊤ := sylow_ne_top_of_not_solvable hns P
  have hN : N ≠ ⊤ := by
    intro he
    let : L.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L with h | h
    · exact hL h
    · exact hPnot (top_unique (h ▸ (show L ≤ P.toSubgroup from inf_le_left)))
  have hcontains (S : Sylow 7 G) (hle : L ≤ S.toSubgroup) : S.toSubgroup ≤ N := by
    let : IsMulCommutative S := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 7) (hsize S).1
    exact (le_centralizer (H := S.toSubgroup)).trans
      ((centralizer_le (show (L : Set G) ⊆ (S : Set G) from hle)).trans (centralizer_le_normalizer _))
  have hp := hcontains P inf_le_left
  have hq := hcontains Q inf_le_right
  let S := P.subtype hp
  let T := Q.subtype hq
  let : Nontrivial (Sylow 7 N) := ⟨⟨T, S, fun he => hQP (Sylow.subtype_injective he)⟩⟩
  have hmore : 1 < Nat.card (Sylow 7 N) := Finite.one_lt_card
  have hmod := card_sylow_modEq_one 7 N
  change Nat.card (Sylow 7 N) % 7 = 1 % 7 at hmod
  have hidx : 8 ≤ S.index := (show 8 ≤ Nat.card (Sylow 7 N) by omega).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (S : Subgroup N).index_ne_zero_of_finite) S.card_dvd_index)
  have hS : Nat.card S = 49 :=
    (Nat.card_congr (subgroupOfEquivOfLe hp).toEquiv).trans (hsize P).1
  have hmul := S.card_mul_index
  rw [hS] at hmul
  have hlarge : 392 ≤ Nat.card N := by omega
  have hindex : 8 ≤ N.index := by
    by_contra! hi
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal N.normalCore).resolve_right
      (fun h => hN (top_le_iff.mp (h ▸ N.normalCore_le)))
    have hf := N.index_normalCore_dvd_factorial_index
    rw [hcore, index_bot] at hf
    exact (by decide : ¬ 49 ∣ Nat.factorial 7) ((show 49 ∣ Nat.card G from ⟨m, hm⟩).trans
      (hf.trans (Nat.factorial_dvd_factorial (by omega))))
  have hbound := Nat.mul_le_mul hlarge hindex
  rw [N.card_mul_index] at hbound
  have := Nat.le_of_dvd (by decide : 0 < 2940) hd
  omega

end Erdos1160

/-- info: 'Erdos1160.card_eq_sixty_of_simple_dvd_2940' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_eq_sixty_of_simple_dvd_2940
