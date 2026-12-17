module

public import Erdos1160.Order12960MaximalThreeKernel

/-! # The extra orbit type fixed by a kernel of order 27 -/

@[expose] public section

open Subgroup

namespace Erdos1160.Order12960

local instance order12960IntersectionPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem sylow_three_maximal_of_four {A : Type*} [Group A] [Finite A] (ha : Nat.card A = 324)
    (hs : Nat.card (Sylow 3 A) = 4) (P : Sylow 3 A) : IsCoatom P.toSubgroup := by
  have hp : Nat.card P = 81 := (sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 4) (k := 4) ha (by decide)).1
  refine ⟨fun h => by rw [h, card_top, ha] at hp; contradiction, ?_⟩
  intro K hlt
  by_contra hprop
  have hd := card_dvd_of_le hlt.le
  have hK := K.card_subgroup_dvd_card
  rw [hp] at hd
  rw [ha] at hK
  have ht := card_lt_of_lt hlt
  rw [hp] at ht
  have hu := card_lt_of_lt (lt_top_iff_ne_top.mpr hprop)
  rw [card_top, ha] at hu
  have test : ∀ k ∈ (324 : ℕ).divisors, 81 ∣ k → 81 < k → k < 324 → k = 162 := by decide +kernel
  have h162 := test _ (Nat.mem_divisors.mpr ⟨hK, by decide⟩) hd ht hu
  let R := P.subtype hlt.le
  have hi : R.index = 2 := (sylow_card_index_of_card_eq_prime_pow_mul R
    (a := 4) (k := 2) h162 (by decide)).2
  have hcount : Nat.card (Sylow 3 K) = 1 := by
    have hd := hi ▸ R.card_dvd_index
    have hh := card_sylow_modEq_one 3 K
    have h : ∀ c ∈ (2 : ℕ).divisors, c ≡ 1 [MOD 3] → c = 1 := by decide
    exact h _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hh
  let : Subsingleton (Sylow 3 K) := Finite.card_le_one_iff_subsingleton.mp hcount.le
  have hn : K ≤ normalizer (P : Set A) :=
    (normal_subgroupOf_iff_le_normalizer hlt.le).mp R.normal_of_subsingleton
  have hN := (normalizer (P : Set A)).card_mul_index
  rw [← P.card_eq_index_normalizer, hs, ha] at hN
  have hle := card_le_of_le hn
  omega

theorem overlap_card_of_kernel_le {G : Type*} [Group G] [Finite G] (H L R : Subgroup G)
    (hh : Nat.card H = 324) (hl : Nat.card L = 324) (hne : H ≠ L)
    (hs : Nat.card (Sylow 3 H) = 4) (hr : Nat.card R = 27)
    (hn : normalizer (R : Set G) = H) (hRL : R ≤ L) : Nat.card (H ⊓ L : Subgroup G) = 81 := by
  let R' := R.subgroupOf L
  have hr' : Nat.card R' = 27 := (Nat.card_congr (subgroupOfEquivOfLe hRL).toEquiv).trans hr
  obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (p := 3) (n := 3) hr').exists_le_sylow
  let T := Q.toSubgroup.map L.subtype
  have hT : Nat.card T = 81 := (card_map_of_injective L.subtype_injective).trans
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 4) (k := 4) hl (by decide)).1
  have hRT : R ≤ T := fun x hx => ⟨⟨x, hRL hx⟩, hQ hx, rfl⟩
  have hTH : T ≤ H := by
    rw [← hn]
    apply (normal_subgroupOf_iff_le_normalizer hRT).mp
    apply normal_of_index_eq_minFac_card
    rw [index_eq_card_div, Nat.card_congr (subgroupOfEquivOfLe hRT).toEquiv, hr, hT]
    decide +kernel
  let K := H ⊓ L
  have hTK : T ≤ K := le_inf hTH (map_subtype_le Q.toSubgroup)
  let P : Sylow 3 H := Sylow.ofCard (T.subgroupOf H) (by
    rw [Nat.card_congr (subgroupOfEquivOfLe hTH).toEquiv, hT, hh]; decide +kernel)
  have hm := sylow_three_maximal_of_four hh hs P
  let K' := K.subgroupOf H
  have hPK : P.toSubgroup ≤ K' := fun _ hx => hTK hx
  have hKproper : K' ≠ ⊤ := by
    intro he
    have hHK : H ≤ K := subgroupOf_eq_top.mp he
    exact hne (eq_of_le_of_card_ge (hHK.trans (show K ≤ L from inf_le_right)) (hl.trans hh.symm).le)
  have hPKeq : P.toSubgroup = K' := eq_of_le_of_not_lt hPK fun h => hKproper (hm.2 _ h)
  have hpc : Nat.card P = 81 := (Nat.card_congr (subgroupOfEquivOfLe hTH).toEquiv).trans hT
  rw [hPKeq] at hpc
  exact (Nat.card_congr (subgroupOfEquivOfLe (show K ≤ H from inf_le_left)).toEquiv).symm.trans hpc

end Erdos1160.Order12960
