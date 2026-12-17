module

public import Erdos1160.Order5040SevenSylow

/-! # Proper overgroups of a Sylow seven normalizer of order 42 -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order5040

local instance order5040OvergroupPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem seven_centralizer_overgroup {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5040) (hs : Nat.card (Sylow 7 G) = 120) (P : Sylow 7 G)
    (hp : Nat.card P = 7) {q : ℕ} [Fact q.Prime] (hq : q = 2 ∨ q = 3)
    (hc : Nat.card (centralizer (P : Set G)) = 7 * q) :
    ∃ H : Subgroup G, normalizer (P : Set G) < H ∧ H.index = 15 := by
  classical
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  let K := (P : Subgroup G).normalizerMonoidHom.ker
  have he : K = C.subgroupOf N := normalizerMonoidHom_ker _
  let : IsCyclic P := isCyclic_of_prime_card hp
  have hPC : P.toSubgroup ≤ C := P.toSubgroup.le_centralizer
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hp])
  let x : C := inclusion hPC u
  have hx : orderOf x = 7 := (orderOf_injective _ (inclusion_injective hPC) u).trans hu
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := C) q (by rw [hc]; exact dvd_mul_left _ _)
  have hcomm : Commute x y := Subtype.ext (mem_centralizer_iff.mp y.property u u.property)
  let : IsCyclic C := isCyclic_of_orderOf_eq_card (x*y) (by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; rcases hq with rfl | rfl <;> decide), hx, hy, hc])
  have hCN := centralizer_le_normalizer (P : Set G)
  let : IsCyclic K := by rw [he]; exact (subgroupOfEquivOfLe hCN).isCyclic.mpr inferInstance
  have hK : Nat.card K = 7*q := by
    rw [he]
    exact (Nat.card_congr (subgroupOfEquivOfLe hCN).toEquiv).trans hc
  let S : Sylow q K := Classical.choice inferInstance
  have hS : Nat.card S = q := by simpa only [pow_one] using (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 7)
    (by rw [hK, pow_one, Nat.mul_comm]) (by rcases hq with rfl | rfl <;> decide)).1
  let R := S.toSubgroup
  let : R.Characteristic := S.characteristic_of_normal inferInstance
  let V := R.map K.subtype
  let : V.Normal := inferInstanceAs ((R.map K.subtype).Normal)
  let W := V.map N.subtype
  have hW : Nat.card W = q := (card_map_of_injective N.subtype_injective).trans
    ((card_map_of_injective K.subtype_injective).trans hS)
  have hNW : N ≤ normalizer (W : Set G) := by
    apply (normal_subgroupOf_iff_le_normalizer (map_subtype_le V)).mp
    change ((V.map N.subtype).comap N.subtype).Normal
    rw [comap_map_eq_self_of_injective N.subtype_injective]
    infer_instance
  obtain ⟨A, hA, hWA, _⟩ := Sylow.exists_subgroup_card_pow_prime_le_le (Fact.out : q.Prime)
    (H := W) (L := ⊤) (n := 2) (by rw [hW]; exact dvd_pow_self _ (by decide))
    (by rw [card_top, hG]; rcases hq with rfl | rfl <;> decide) le_top
  let : IsMulCommutative A := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := q) hA
  have hAW : A ≤ normalizer (W : Set G) :=
    ((A.le_centralizer).trans (centralizer_le (show (W : Set G) ⊆ A from hWA))).trans
      (centralizer_le_normalizer _)
  have hN := N.card_mul_index
  rw [← P.card_eq_index_normalizer, hs, hG] at hN
  have hn : Nat.card N = 42 := by omega
  have hstrict : N < normalizer (W : Set G) := by
    refine lt_of_le_of_ne hNW fun h => ?_
    rw [← h] at hAW
    have hd := card_dvd_of_le hAW
    rw [hA, hn] at hd
    rcases hq with rfl | rfl <;> norm_num at hd
  have hproper : normalizer (W : Set G) ≠ ⊤ := by
    intro h
    let : W.Normal := normalizer_eq_top_iff.mp h
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal W with h | h
    · rw [h, card_bot] at hW
      rcases hq with rfl | rfl <;> contradiction
    · rw [h, card_top, hG] at hW
      rcases hq with rfl | rfl <;> contradiction
  exact ⟨_, hstrict, seven_overgroup_index hG hs P _ hstrict hproper⟩

end Erdos1160.Order5040
