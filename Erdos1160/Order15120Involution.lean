module

public import Erdos1160.FusedInvolutionTransfer
import all Erdos1160.OrderOneThousandEightInvolutionIncidence
import Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.Order15120

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {G : Type} [Group G] [Finite G] [Fact (Nat.Prime 2)]

private theorem sylow_centralizer_card {t : G}
    (ht : orderOf t = 2) (htC : Nat.card (Subgroup.centralizer {t}) = 28)
    (S : Sylow 2 G) (hS : Nat.card S = 16) (x : S) (hx : IsConj t (x : G)) :
    Nat.card (Subgroup.centralizer ({x} : Set S)) = 4 := by
  let C := Subgroup.centralizer ({x} : Set S)
  have hxC := centralizer_card_of_isConj htC hx
  have hxord : orderOf x = 2 :=
    (Subgroup.orderOf_coe x).symm.trans ((conj_orderOf hx).symm.trans ht)
  have hle : C.map S.toSubgroup.subtype ≤ Subgroup.centralizer ({(x : G)} : Set G) := by
    change (Subgroup.centralizer ({x} : Set S)).map S.toSubgroup.subtype ≤
      Subgroup.centralizer {S.toSubgroup.subtype x}
    simpa only [Set.image_singleton] using
      Subgroup.map_centralizer_le_centralizer_image ({x} : Set S) S.toSubgroup.subtype
  have hd28 := Subgroup.card_dvd_of_le hle
  rw [Subgroup.card_map_of_injective S.toSubgroup.subtype_injective, hxC] at hd28
  have hd16 : Nat.card C ∣ 16 := hS ▸ C.card_subgroup_dvd_card
  have hd4 : Nat.card C ∣ 4 := Nat.dvd_gcd hd16 hd28
  have hxmem : x ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have hd2 : 2 ∣ Nat.card C := by
    simpa only [hxord] using C.orderOf_dvd_natCard hxmem
  have hsmall : ∀ n : Fin 5, n.val ∣ 4 → 2 ∣ n.val → n.val = 2 ∨ n.val = 4 := by decide +kernel
  rcases hsmall ⟨Nat.card C, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd4)⟩ hd4 hd2 with
    hC | hC
  · change Nat.card C = 2 at hC
    have hz : 2 ≤ Nat.card (Subgroup.center S) := by
      obtain ⟨k, hk, hk_eq⟩ := IsPGroup.card_center_eq_prime_pow (p := 2) (n := 4) hS (by decide)
      rw [hk_eq]
      exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hk
    have hcenter : Subgroup.center S ≤ C := Subgroup.center_le_centralizer _
    have heq : Subgroup.center S = C :=
      Subgroup.eq_of_le_of_card_ge hcenter (by rw [hC]; exact hz)
    have hxz : x ∈ Subgroup.center S := by rw [heq]; exact hxmem
    have hle' : S.toSubgroup ≤ Subgroup.centralizer ({(x : G)} : Set G) := by
      intro y hy
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (Subgroup.mem_center_iff.mp hxz (⟨y, hy⟩ : S)))
    have hd := Subgroup.card_dvd_of_le hle'
    rw [hS, hxC] at hd
    exact ((by decide : ¬ 16 ∣ 28) hd).elim
  · exact hC

theorem no_involution_centralizer_twenty_eight [IsSimpleGroup G] (hG : Nat.card G = 15120)
    (t : G) (ht : orderOf t = 2) (htC : Nat.card (centralizer {t}) = 28) : False := by
  let T := zpowers t
  have hT : IsPGroup 2 T := IsPGroup.of_card (n := 1) (by
    change Nat.card (zpowers t) = 2 ^ 1
    rw [Nat.card_zpowers, ht, pow_one])
  obtain ⟨S, hTS⟩ := hT.exists_le_sylow
  let x : S := ⟨t, hTS (mem_zpowers t)⟩
  have hS := (sylow_card_index_of_card_eq_prime_pow_mul S (a := 4) (k := 945) hG (by decide)).1
  have hx : IsConj t (x : G) := IsConj.refl _
  have hsq : x ^ 2 = 1 := by
    apply Subtype.ext
    change t ^ 2 = 1
    simpa only [ht] using pow_orderOf_eq_one t
  have hxC := sylow_centralizer_card ht htC S hS x hx
  have hC : Nat.card (conjugatesOf t) = 540 := by
    have h := (centralizer ({t} : Set G)).card_mul_index
    rw [htC, hG, Subgroup.index_centralizer_eq_ncard, ← Nat.card_coe_set_eq] at h
    omega
  let e : {y : S // IsConj t (y : G)} ≃ {y : G // IsConj t y ∧ y ∈ S} :=
    { toFun := fun y => ⟨y.val, y.property, y.val.property⟩
      invFun := fun y => ⟨⟨y.val, y.property.2⟩, y.property.1⟩
      left_inv := by rintro ⟨⟨y, hSy⟩, hy⟩; rfl
      right_inv := by rintro ⟨y, hy, hSy⟩; rfl }
  have hi := sylow_two_incidence_count t ht S
  rw [hC, ← Nat.card_congr e] at hi
  have hsodd := card_sylow_modEq_one 2 G
  have hfodd := fixedBy_card_modEq_two ht
  let k := Nat.card {y : S // IsConj t (y : G)}
  have hsub : {y : S | IsConj t (y : G)} ⊆ {y : S | y ^ 2 = 1} := by
    intro y hy
    have hyord : orderOf y = 2 :=
      (orderOf_coe y).symm.trans ((conj_orderOf hy).symm.trans ht)
    change y ^ 2 = 1
    simpa only [hyord] using pow_orderOf_eq_one y
  have hcap := (Set.ncard_le_ncard hsub).trans
    (involution_card_le_ten_of_centralizer_four hS x hsq hxC)
  rw [← Nat.card_coe_set_eq] at hcap
  have hk₁ : Nat.card (Sylow 2 G) % 2 = 1 := hsodd
  have hk₂ : Nat.card (fixedBy (Sylow 2 G) t) % 2 = 1 := hfodd.symm.trans hsodd
  have heq := congrArg (fun i : ℕ => i % 8) hi
  change (Nat.card (Sylow 2 G) * k) % 8 = (540 * Nat.card (fixedBy (Sylow 2 G) t)) % 8 at heq
  rw [Nat.mul_mod, Nat.mul_mod 540] at heq
  have hk : k = 4 := by
    change k ≤ 10 at hcap
    change (Nat.card (Sylow 2 G) % 8 * (k % 8)) % 8 =
      (4 * (Nat.card (fixedBy (Sylow 2 G) t) % 8)) % 8 at heq
    have htest : ∀ a b : Fin 8, a.val % 2 = 1 → b.val % 2 = 1 → ∀ d : Fin 11,
        (a.val * (d.val % 8)) % 8 = (4 * b.val) % 8 → d.val = 4 := by decide +kernel
    exact htest ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩
      (by simpa using hk₁) (by simpa using hk₂) ⟨k, by omega⟩ heq
  have hle : conjugatesOf x ⊆ {y : S | IsConj t (y : G)} := by
    intro y hy
    obtain ⟨a, ha⟩ := isConj_iff.mp hy
    exact hx.trans (isConj_iff.mpr ⟨a, congrArg Subtype.val ha⟩)
  have hxc : (conjugatesOf x).ncard = 4 := by
    have h := (centralizer ({x} : Set S)).card_mul_index
    rw [hxC, hS, Subgroup.index_centralizer_eq_ncard] at h
    omega
  have hset : conjugatesOf x = {y : S | IsConj t (y : G)} :=
    Set.eq_of_subset_of_ncard_le hle (by rw [hxc, ← Nat.card_coe_set_eq]; exact hk.le)
  have hfuse (a : G) (ha : a⁻¹ * t * a ∈ (S : Subgroup G)) :
      ∃ s : S, (⟨a⁻¹ * t * a, ha⟩ : S) = s⁻¹ * x * s := by
    let y : S := ⟨a⁻¹ * t * a, ha⟩
    have hy : IsConj t (y : G) := isConj_iff.mpr ⟨a⁻¹, by simp only [y, inv_inv]⟩
    have hxy : y ∈ conjugatesOf x := hset.symm ▸ hy
    obtain ⟨b, hb⟩ := isConj_iff.mp hxy
    exact ⟨b⁻¹, by simpa only [inv_inv] using hb.symm⟩
  obtain ⟨N, hn, hi, _⟩ := exists_normal_index_two_of_fused_sylow_sixteen_involution S hS x hsq hxC hfuse
  let : N.Normal := hn
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with h | h <;> rw [h] at hi
  · rw [index_bot, hG] at hi
    contradiction
  · simp at hi

end Erdos1160.Order15120
