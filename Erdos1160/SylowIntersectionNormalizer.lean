module

public import Erdos1160.SylowSmallOrbit

/-! # The normalizer of a Sylow intersection in the 160-Sylow branch -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order25920

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem exists_order324_of_sylow160 (hG : Nat.card G = 25920)
    (hE : Nat.card (Sylow 3 G) = 160) (large : ∀ H : Subgroup G, H ≠ ⊤ → 40 < H.index) :
    ∃ H : Subgroup G, Nat.card H = 324 ∧ Nat.card (Sylow 3 H) = 4 := by
  let P : Sylow 3 G := default
  obtain ⟨Q,hR⟩ := exists_sylow_intersection_27 hG hE P
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  have size (S : Sylow 3 G) : Nat.card S = 81 := by rw [S.card_eq_multiplicity,hG]; decide +kernel
  have into (S : Sylow 3 G) (h : R ≤ S.toSubgroup) : S.toSubgroup ≤ H := by
    apply (normal_subgroupOf_iff_le_normalizer h).mp
    apply normal_of_index_eq_minFac_card
    rw [index_eq_card_div, Nat.card_congr (subgroupOfEquivOfLe h).toEquiv,size]
    rw [show Nat.card R = 27 from hR]
    decide +kernel
  have hp := into P inf_le_left
  have hq := into Q inf_le_right
  have proper : H ≠ ⊤ := by
    intro eq
    let : R.Normal := normalizer_eq_top_iff.mp eq
    change Nat.card R = 27 at hR
    rcases Subgroup.Normal.eq_bot_or_eq_top R with h | h
    · rw [h,card_bot] at hR; contradiction
    · rw [h,card_top,hG] at hR; contradiction
  have ne : P ≠ Q := by
    rintro rfl
    rw [inf_idem,size] at hR
    contradiction
  let : Nontrivial (Sylow 3 H) := ⟨P.subtype hp,Q.subtype hq,fun h => ne (Sylow.subtype_injective h)⟩
  have count : 1 < Nat.card (Sylow 3 H) := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  let S := P.subtype hp
  have sSize : Nat.card S = 81 := (Nat.card_congr (subgroupOfEquivOfLe hp).toEquiv).trans (size P)
  have localSize := S.toSubgroup.card_mul_index
  rw [sSize] at localSize
  have allSize := H.card_mul_index
  rw [← localSize,hG,Nat.mul_assoc] at allSize
  have prod : S.index * H.index = 320 := by omega
  have bound : S.index ≤ 7 := by
    by_contra! bad
    have := Nat.mul_le_mul bad (large H proper)
    omega
  have pos : 0 < S.index := Nat.pos_of_ne_zero S.toSubgroup.index_ne_zero_of_finite
  have cert : ∀ m ∈ (320 : ℕ).divisors, m ≤ 7 → ∀ c ∈ m.divisors,
      1 < c → c ≡ 1 [MOD 3] → m = 4 ∧ c = 4 := by decide +kernel
  obtain ⟨m,c⟩ := cert _ (Nat.mem_divisors.mpr ⟨⟨H.index,prod.symm⟩,by decide⟩) bound _
    (Nat.mem_divisors.mpr ⟨S.card_dvd_index,pos.ne'⟩) count (card_sylow_modEq_one 3 H)
  exact ⟨H,by omega,c⟩

end Erdos1160.Order25920
