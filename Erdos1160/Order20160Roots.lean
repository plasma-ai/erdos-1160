module

public import Erdos1160.Order20160Transfer

/-!
# Counting elements with order divisible by three

Raising an element to the power 17920 kills its prime-to-three part
and fixes its three-part. For every nonidentity three-element, a coset
of the normal complement in its centralizer lies in the corresponding
fiber. Its size bounds the number of Sylow subgroups through the element.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.Order20160

set_option maxHeartbeats 3600000

local instance threeRoots : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

private theorem root_count (hG : Nat.card G = 20160) (ht : Nat.card (Sylow 3 G) = 1120)
    (x : G) (hx : x ≠ 1) (P : Sylow 3 G) (hp : x ∈ P) :
    Nat.card {Q : Sylow 3 G // x ∈ Q} ≤ Nat.card {y : G // y ^ 17920 = x} := by
  obtain ⟨K, _, hk, _, hle⟩ := three_complement hG ht P hp hx
  have hxp : x ^ 17920 = x := by
    have hd := P.toSubgroup.orderOf_dvd_natCard hp
    rw [(sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 2240) hG (by decide)).1] at hd
    rw [show 17920 = 3 ^ 2 * 1991 + 1 by decide, pow_succ, pow_mul,
      orderOf_dvd_iff_pow_eq_one.mp hd, one_pow, one_mul]
  have hy (k : K) : (x * k.val.val) ^ 17920 = x := by
    have hcomm : Commute x k.val.val :=
      mem_centralizer_iff.mp k.val.property x (Set.mem_singleton x)
    have hd : orderOf k.val.val ∣ 17920 :=
      (orderOf_coe k.val).dvd.trans ((K.orderOf_dvd_natCard k.property).trans
        (hk.trans (by decide : 2240 ∣ 17920)))
    rw [hcomm.mul_pow, hxp, orderOf_dvd_iff_pow_eq_one.mp hd, mul_one]
  let f (k : K) : {y : G // y ^ 17920 = x} := ⟨x * k.val.val, hy k⟩
  exact hle.trans (Nat.card_le_card_of_injective f (fun _ _ he =>
    Subtype.ext (Subtype.ext (mul_left_cancel (congrArg Subtype.val he)))))

theorem three_bound (hG : Nat.card G = 20160) (ht : Nat.card (Sylow 3 G) = 1120) :
    8960 ≤ Nat.card {y : G // y ^ 17920 ≠ 1} := by
  classical
  let : Fintype (Sylow 3 G) := Fintype.ofFinite _
  let S := univ.filter fun y : G => y ^ 17920 ≠ 1
  let A (P : Sylow 3 G) := univ.filter fun x : G => x ≠ 1 ∧ x ∈ P
  have hc (P : Sylow 3 G) : (A P).card = 8 := by
    have he : A P = (univ.filter fun x : G => x ∈ P).erase 1 := by
      ext x
      simp [A]
    rw [he, card_erase_of_mem (show (1 : G) ∈ (univ.filter fun x : G => x ∈ P) from
      mem_filter.mpr ⟨mem_univ _, P.one_mem⟩)]
    have hp := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 2240) hG (by decide)).1
    change (univ.filter fun x : G => x ∈ P.toSubgroup).card - 1 = 8
    simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hp
  have he : 8960 = ∑ x : G, (univ.filter fun P : Sylow 3 G => x ≠ 1 ∧ x ∈ P).card := by
    have hsum : 8960 = ∑ P : Sylow 3 G, (A P).card := by
      rw [sum_congr rfl (fun P _ => hc P), sum_const, smul_eq_mul, card_univ,
        ← Nat.card_eq_fintype_card, ht]
    rw [hsum]
    simp only [A, card_filter]
    exact sum_comm
  have hs : Nat.card {y : G // y ^ 17920 ≠ 1} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [he, hs, card_eq_sum_card_fiberwise (s := S) (t := univ) (f := fun y => y ^ 17920)
    (fun _ _ => mem_univ _)]
  apply sum_le_sum
  intro x _
  by_cases hx : x = 1
  · simp [hx]
  by_cases hp : ∃ P : Sylow 3 G, x ∈ P
  · obtain ⟨P, hp⟩ := hp
    have hset : S.filter (fun y => y ^ 17920 = x) = univ.filter (fun y : G => y ^ 17920 = x) := by
      ext y
      simp [S]
      exact fun he => he ▸ hx
    rw [hset]
    simpa [hx, Nat.card_eq_fintype_card, Fintype.card_subtype] using root_count hG ht x hx P hp
  push Not at hp
  simp [hp]

end Erdos1160.Order20160
