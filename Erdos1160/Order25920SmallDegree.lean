module

public import Erdos1160.SylowSixtyFour

/-! # A simple group of order 25920 has a proper subgroup of index at most 40 -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order25920

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- In a group of order 324 with four Sylow 3-subgroups, each is maximal. -/
private theorem maximal_local_sylow {A : Type*} [Group A] [Finite A] (ha : Nat.card A = 324)
    (hs : Nat.card (Sylow 3 A) = 4) (P : Sylow 3 A) : IsCoatom P.toSubgroup := by
  have hp : Nat.card P = 81 := by rw [P.card_eq_multiplicity,ha]; decide +kernel
  refine ⟨fun h => by rw [h,card_top,ha] at hp; contradiction, ?_⟩
  intro K hlt
  by_contra proper
  have hd := card_dvd_of_le hlt.le
  have hK := K.card_subgroup_dvd_card
  rw [hp] at hd
  rw [ha] at hK
  have ht := card_lt_of_lt hlt
  rw [hp] at ht
  have hu := card_lt_of_lt (lt_top_iff_ne_top.mpr proper)
  rw [card_top,ha] at hu
  have test : ∀ k ∈ (324 : ℕ).divisors, 81 ∣ k → 81 < k → k < 324 → k = 162 := by decide +kernel
  have h162 := test _ (Nat.mem_divisors.mpr ⟨hK,by decide⟩) hd ht hu
  let R := P.subtype hlt.le
  have hi : R.index = 2 := by
    rw [R.toSubgroup.index_eq_card_div,R.card_eq_multiplicity,h162]
    decide +kernel
  have hcount : Nat.card (Sylow 3 K) = 1 := by
    have h := hi ▸ R.card_dvd_index
    have test : ∀ c ∈ (2 : ℕ).divisors, c ≡ 1 [MOD 3] → c = 1 := by decide
    exact test _ (Nat.mem_divisors.mpr ⟨h,by decide⟩) (card_sylow_modEq_one 3 K)
  let : Subsingleton (Sylow 3 K) := Finite.card_le_one_iff_subsingleton.mp hcount.le
  have hn : K ≤ normalizer (P : Set A) :=
    (normal_subgroupOf_iff_le_normalizer hlt.le).mp R.normal_of_subsingleton
  have hN := (normalizer (P : Set A)).card_mul_index
  rw [← P.card_eq_index_normalizer,hs,ha] at hN
  have hle := card_le_of_le hn
  omega

/-- Every simple group of order 25920 has a nontrivial coset action of degree at most 40. -/
theorem exists_small_index {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 25920) : ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 40 := by
  by_contra! large
  let P : Sylow 3 G := default
  let N := normalizer (P : Set G)
  have psize : Nat.card P = 81 := by rw [P.card_eq_multiplicity,hG]; decide +kernel
  have proper : N ≠ ⊤ := by
    intro ht
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp ht
    rcases Subgroup.Normal.eq_bot_or_eq_top P.toSubgroup with hb | ht
    · rw [hb,card_bot] at psize; contradiction
    · rw [ht,card_top,hG] at psize; contradiction
  have hi : P.index = 320 := by rw [P.toSubgroup.index_eq_card_div,psize,hG]
  have hdiv := P.card_dvd_index
  rw [hi] at hdiv
  have gt : 40 < Nat.card (Sylow 3 G) := P.card_eq_index_normalizer.symm ▸ large N proper
  have cert : ∀ k ∈ (320 : ℕ).divisors, 40 < k → k ≡ 1 [MOD 3] → k = 64 ∨ k = 160 := by
    decide +kernel
  have contradiction (h : ∃ H : Subgroup G, H ≠ ⊤ ∧ H.index ≤ 40) : False := by
    obtain ⟨H,hp,hs⟩ := h
    exact (large H hp).not_ge hs
  rcases cert _ (Nat.mem_divisors.mpr ⟨hdiv,by decide⟩) gt (card_sylow_modEq_one 3 G) with h | h
  · exact contradiction (small_index_of_sylow64 hG h)
  · obtain ⟨H,hH,hn⟩ := exists_order324_of_sylow160 hG h large
    exact contradiction (small_index_of_order324_subgroup hG h H hH hn
      (fun _ => maximal_local_sylow))

end Erdos1160.Order25920
