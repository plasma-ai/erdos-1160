module

public import Erdos1160.Order3360SevenFive
import all Erdos1160.Order1680Simple
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.OrderThirtySharp

/-! # Excluding simple groups of order 3360 with 120 Sylow seven subgroups -/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem order3360_characteristic_three {K : Type*} [Group K] [Finite K] [Fact (Nat.Prime 3)]
    (hK : Nat.card K = 15 ∨ Nat.card K = 30) :
    ∃ T : Subgroup K, T.Characteristic ∧ Nat.card T = 3 := by
  rcases hK with h | h
  · let : IsCyclic K := isCyclic_of_card_fifteen h
    let : CommGroup K := { (inferInstance : Group K) with mul_comm := IsMulCommutative.is_comm.comm }
    let T : Sylow 3 K := default
    exact ⟨T, T.characteristic_of_normal inferInstance,
      (sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 5) h (by decide)).1⟩
  · obtain ⟨H, hHn, hH, hC⟩ := exists_normal_cyclic_fifteen_of_card_thirty h
    let : H.Normal := hHn
    let : IsCyclic H := hC
    let : CommGroup H := { (inferInstance : Group H) with mul_comm := IsMulCommutative.is_comm.comm }
    let P : Sylow 3 H := default
    let : (P : Subgroup H).Characteristic := P.characteristic_of_normal inferInstance
    let D := (P : Subgroup H).map H.subtype
    have hD : Nat.card D = 3 := (Subgroup.card_map_of_injective H.subtype_injective).trans
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 5) hH (by decide)).1
    let T : Sylow 3 K := Sylow.ofCard D (by rw [hD, h]; decide +kernel)
    exact ⟨D, T.characteristic_of_normal (inferInstanceAs D.Normal), hD⟩

private theorem order3360_no_fifty_six {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 3)] [Fact (Nat.Prime 5)] (hG : Nat.card G = 3360)
    (hns : ¬ Group.IsSolvable G) (h5 : Nat.card (Sylow 5 G) = 56) : False := by
  let P : Sylow 5 G := default
  let M := normalizer (P : Set G)
  let f := (P : Subgroup G).normalizerMonoidHom
  let K := f.ker
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 672) hG (by decide)).1
  have hm := order3360_normalizer_mul_count P hG
  rw [h5] at hm
  have hM : Nat.card M = 60 := by change Nat.card (normalizer (P : Set G)) = 60; omega
  obtain ⟨_, hd, hg⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  have hmul := Subgroup.card_ker_mul_card_range f
  change Nat.card K * Nat.card f.range = Nat.card M at hmul
  change 1 < Nat.card f.range at hg
  change Nat.card f.range ∣ 4 at hd
  have htest : ∀ d ∈ (4 : ℕ).divisors, 1 < d → d = 2 ∨ d = 4 := by decide +kernel
  have hK : Nat.card K = 15 ∨ Nat.card K = 30 := by
    rcases htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hg with h | h <;> rw [h, hM] at hmul <;> omega
  obtain ⟨T, hTc, hT⟩ := order3360_characteristic_three hK
  let : T.Characteristic := hTc
  let U := T.map K.subtype
  let D := U.map M.subtype
  have hD : Nat.card D = 3 := (Subgroup.card_map_of_injective M.subtype_injective).trans
    ((Subgroup.card_map_of_injective K.subtype_injective).trans hT)
  let Q : Sylow 3 G := Sylow.ofCard D (by rw [hD, hG]; decide +kernel)
  let N := normalizer (Q : Set G)
  have hMN : M ≤ N := by
    change M ≤ normalizer (D : Set G)
    have h := Subgroup.le_normalizer_map (H := U) M.subtype
    simpa only [U.normalizer_eq_top, Subgroup.map_top, Subgroup.range_subtype] using h
  have hPN : (P : Subgroup G) ≤ N := P.le_normalizer.trans hMN
  let V := P.subtype hPN
  have hrel : M.relIndex N = Nat.card (Sylow 5 N) := by
    change (M.subgroupOf N).index = _
    rw [V.card_eq_index_normalizer]
    exact congrArg Subgroup.index (Subgroup.subgroupOf_normalizer_eq hPN)
  have hmul' := Subgroup.relIndex_mul_index hMN
  rw [hrel, show N.index = Nat.card (Sylow 3 G) from Q.card_eq_index_normalizer.symm,
    show M.index = 56 from P.card_eq_index_normalizer.symm.trans h5] at hmul'
  let a := Nat.card (Sylow 3 G)
  let b := Nat.card (Sylow 5 N)
  have hab : b * a = 56 := hmul'
  have ha : a ∣ 56 := hab ▸ dvd_mul_left _ _
  have hb : b = 56 / a := by rw [← hab, Nat.mul_div_cancel _ Nat.card_pos]
  have hm5 := card_sylow_modEq_one 5 N
  change b ≡ 1 [MOD 5] at hm5
  rw [hb] at hm5
  have hcheck : ∀ x ∈ (56 : ℕ).divisors, x ≡ 1 [MOD 3] → 56 / x ≡ 1 [MOD 5] → x = 1 := by decide +kernel
  have he := hcheck a (Nat.mem_divisors.mpr ⟨ha, by decide⟩) (card_sylow_modEq_one 3 G) hm5
  exact false_of_unique_prime_sylow hns Q hD he

private theorem order3360_no_three_hundred_thirty_six {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 3)] [Fact (Nat.Prime 5)] [Fact (Nat.Prime 7)] (hG : Nat.card G = 3360)
    (hns : ¬ Group.IsSolvable G) (h5 : Nat.card (Sylow 5 G) = 336)
    (h7 : Nat.card (Sylow 7 G) = 120) : False := by
  let A (p : ℕ) : Set G := {x | p ∣ orderOf x}
  have hC7 (P : Sylow 7 G) : Nat.card (centralizer (P : Set G)) = 7 * 2 :=
    order3360_seven_centralizer hG hns h7 P
  have hC5 (P : Sylow 5 G) : Nat.card (centralizer (P : Set G)) = 5 * 1 := by
    have hp := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 672) hG (by decide)).1
    obtain ⟨hm, hd, hgt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hp
    have h := order3360_normalizer_mul_count P hG
    rw [h5] at h
    rw [show Nat.card (normalizer (P : Set G)) = 10 by omega] at hm
    let a := Nat.card (P : Subgroup G).normalizerMonoidHom.range
    have ha : a ∣ 10 := hm ▸ dvd_mul_left _ _
    have hb : a ∣ 2 := Nat.dvd_gcd hd ha
    have ha₂ : a = 2 := by have := Nat.le_of_dvd (by decide : 0 < 2) hb; change 1 < a at hgt; omega
    change Nat.card (centralizer (P : Set G)) * a = 10 at hm
    rw [ha₂] at hm
    omega
  let Q : Sylow 3 G := default
  have hQ : Nat.card Q = 3 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 1120) hG (by decide)).1
  let : IsCyclic Q := isCyclic_of_prime_card hQ
  let : IsMulCommutative Q := (inferInstance : IsCyclic Q).isMulCommutative
  have hle : (Q : Subgroup G) ≤ centralizer (Q : Set G) := Subgroup.le_centralizer (H := (Q : Subgroup G))
  have hd3 : 3 ∣ Nat.card (centralizer (Q : Set G)) := by
    have h := Subgroup.card_dvd_of_le hle
    rwa [show Nat.card (Q : Subgroup G) = 3 from hQ] at h
  obtain ⟨c, hc⟩ := hd3
  have hC3 (P : Sylow 3 G) : Nat.card (centralizer (P : Set G)) = 3 * c :=
    (order1680_sylow_centralizer_card_eq P Q).trans hc
  obtain ⟨hm3, hd₂, hgt₂⟩ := order1680_prime_sylow_centralizer_arithmetic hns Q hQ
  have haction := ((Nat.dvd_prime Nat.prime_two).mp hd₂).resolve_left (by omega : _ ≠ 1)
  rw [haction, hc] at hm3
  have hprod := order3360_normalizer_mul_count Q hG
  rw [← hm3, show 3 * c * 2 * Nat.card (Sylow 3 G) = 6 * (Nat.card (Sylow 3 G) * c) by ring] at hprod
  have h3 : Nat.card (Sylow 3 G) * c = 560 := by omega
  have hA3 : 1120 ≤ (A 3).ncard := by
    have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 3) (m := 1120) hG (by decide) hC3
    change Nat.card (Sylow 3 G) * 2 * c ≤ (A 3).ncard at h
    have he : Nat.card (Sylow 3 G) * 2 * c = Nat.card (Sylow 3 G) * c * 2 := by ac_rfl
    rwa [he, h3] at h
  have hA5 : 1344 ≤ (A 5).ncard := by
    have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 5) (m := 672) hG (by decide) hC5
    change Nat.card (Sylow 5 G) * 4 * 1 ≤ (A 5).ncard at h
    rwa [h5] at h
  have hA7 : 1440 ≤ (A 7).ncard := by
    have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 7) (m := 480) hG (by decide) hC7
    change Nat.card (Sylow 7 G) * 6 * 2 ≤ (A 7).ncard at h
    rwa [h7] at h
  have h35 : Disjoint (A 3) (A 5) := by
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨P, hp⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf
      (fun Q : Sylow 5 G => (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 672) hG (by decide)).1) hy hx
    rw [hC5 P] at hp
    norm_num at hp
  have hd7 (q : ℕ) (hq : ¬ q ∣ 14) : Disjoint (A q) (A 7) := by
    rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨P, hp⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf
      (fun Q : Sylow 7 G => (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 480) hG (by decide)).1) hy hx
    exact hq (by simpa only [hC7 P] using hp)
  have hd : Disjoint (A 3 ∪ A 5) (A 7) := disjoint_sup_left.mpr ⟨hd7 3 (by decide), hd7 5 (by decide)⟩
  have hsum := Set.ncard_le_card ((A 3 ∪ A 5) ∪ A 7)
  rw [Set.ncard_union_eq hd, Set.ncard_union_eq h35, hG] at hsum
  omega

theorem false_of_order3360_simple_of_sylow_seven_count {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 3360) (hns : ¬ Group.IsSolvable G) (h7 : Nat.card (Sylow 7 G) = 120) : False := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  rcases order3360_simple_five_cases hG hns h7 with h | h
  · exact order3360_no_fifty_six hG hns h
  · exact order3360_no_three_hundred_thirty_six hG hns h h7

end Erdos1160
