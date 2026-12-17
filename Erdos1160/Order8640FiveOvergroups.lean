module

public import Erdos1160.Order8640And9072ProperCatalogue
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1980SylowEleven
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # The maximal overgroups of the Sylow five normalizer at order 8640 -/

@[expose] public section

open Subgroup Equiv
namespace Erdos1160.Order8640

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem five_structure (hG : Nat.card G = 8640) (hns : ¬ Group.IsSolvable G) (P : Sylow 5 G) :
    Nat.card P = 5 ∧
      (Nat.card (Sylow 5 G) = 36 ∨ Nat.card (Sylow 5 G) = 96 ∨ Nat.card (Sylow 5 G) = 216) ∧
      Nat.card (normalizer (P : Set G)) = 8640 / Nat.card (Sylow 5 G) := by
  obtain ⟨hp, hn, hd, ht⟩ := actual_incidence_conditions (a := 1728) 3 (by decide : 2 < 8640)
    hG (by decide) (by decide) hns P
  have test : ∀ r ∈ (1728 : ℕ).divisors, primeSylowIncidenceConditions 3 8640 5 r →
      r = 36 ∨ r = 96 ∨ r = 216 := by decide +kernel
  exact ⟨hp, test _ hd ht, hn⟩

theorem five_overgroups (hG : Nat.card G = 8640) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 5 G) (M : Subgroup G) (hM : M ≠ ⊤) (hNM : normalizer (P : Set G) < M) :
    (Nat.card (Sylow 5 G) = 96 ∧ M.index = 16) ∨
      (Nat.card (Sylow 5 G) = 216 ∧ M.index = 36) := by
  let N := normalizer (P : Set G)
  have hPM := P.le_normalizer.trans hNM.le
  let R := P.subtype hPM
  have hRN : normalizer (R : Set M) = N.subgroupOf M := (subgroupOf_normalizer_eq hPM).symm
  have hNc : Nat.card (normalizer (R : Set M)) = Nat.card N := by
    rw [hRN, Nat.card_congr (subgroupOfEquivOfLe hNM.le).toEquiv]
  have hprod := (normalizer (R : Set M)).card_mul_index
  rw [hNc, ← R.card_eq_index_normalizer] at hprod
  have hNM' : Nat.card N < Nat.card M := card_lt_of_lt hNM
  rw [← hprod] at hNM'
  have hMprod := M.card_mul_index
  rw [hG, ← hprod, Nat.mul_assoc] at hMprod
  have hi := one_lt_index_of_ne_top hM
  have hmod := card_sylow_modEq_one 5 M
  have hfac : 8640 ∣ M.index.factorial := by
    let f := MulAction.toPermHom G (G ⧸ M)
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal M.normalCore).resolve_right
      (fun he => hM (top_le_iff.mp (he ▸ M.normalCore_le)))
    have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (M.normalCore_eq_ker.symm.trans hcore)
    have hd := card_dvd_of_injective f hf
    rwa [Nat.card_perm, hG, ← M.index_eq_card] at hd
  have h6 : M.index ≠ 6 := fun he => (by decide : ¬ 8640 ∣ (6 : ℕ).factorial) (he ▸ hfac)
  obtain ⟨_, hr, hN⟩ := five_structure hG hns P
  change Nat.card N = _ at hN
  rcases hr with hr | hr | hr
  · rw [hr] at hN
    change Nat.card N = 240 at hN
    rw [hN] at hMprod hNM'
    have he : Nat.card (Sylow 5 M) * M.index = 36 := by omega
    have ht : ∀ d ∈ (36 : ℕ).divisors, d ≡ 1 [MOD 5] → d = 1 ∨ d = 6 ∨ d = 36 := by decide
    rcases ht _ (Nat.mem_divisors.mpr ⟨⟨_, he.symm⟩, by decide⟩) hmod with h | h | h <;> rw [h] at he hNM' <;> omega
  · left
    refine ⟨hr, ?_⟩
    rw [hr] at hN
    change Nat.card N = 90 at hN
    rw [hN] at hMprod hNM'
    have he : Nat.card (Sylow 5 M) * M.index = 96 := by omega
    have ht : ∀ d ∈ (96 : ℕ).divisors, d ≡ 1 [MOD 5] → d = 1 ∨ d = 6 ∨ d = 16 ∨ d = 96 := by decide
    rcases ht _ (Nat.mem_divisors.mpr ⟨⟨_, he.symm⟩, by decide⟩) hmod with h | h | h | h <;> rw [h] at he hNM' <;> omega
  · right
    refine ⟨hr, ?_⟩
    rw [hr] at hN
    change Nat.card N = 40 at hN
    rw [hN] at hMprod hNM'
    have he : Nat.card (Sylow 5 M) * M.index = 216 := by omega
    have ht : ∀ d ∈ (216 : ℕ).divisors, d ≡ 1 [MOD 5] → d = 1 ∨ d = 6 ∨ d = 36 ∨ d = 216 := by decide
    rcases ht _ (Nat.mem_divisors.mpr ⟨⟨_, he.symm⟩, by decide⟩) hmod with h | h | h | h <;> rw [h] at he hNM' <;> omega

theorem exists_index_sixteen_of_ninety_six (hG : Nat.card G = 8640)
    (hns : ¬ Group.IsSolvable G) (P : Sylow 5 G) (hr : Nat.card (Sylow 5 G) = 96) :
    ∃ M : Subgroup G, IsCoatom M ∧ normalizer (P : Set G) < M ∧ M.index = 16 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let N := normalizer (P : Set G)
  obtain ⟨hP, _, hN⟩ := five_structure hG hns P
  rw [hr] at hN
  change Nat.card N = 90 at hN
  let R : Sylow 3 N := default
  let D := R.toSubgroup.map N.subtype
  have hR := sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) (k := 10) hN (by decide)
  have hD : Nat.card D = 9 := (card_map_of_injective N.subtype_injective).trans hR.1
  let W := P.toSubgroup.subgroupOf N
  have hW : Nat.card W = 5 := (Nat.card_congr (subgroupOfEquivOfLe P.le_normalizer).toEquiv).trans hP
  have hWN : W.Normal := (normal_subgroupOf_iff_le_normalizer P.le_normalizer).mpr le_rfl
  have hc := le_centralizer_of_coprime_prime_normalizer W R.toSubgroup hW
    (normalizer_eq_top_iff.mpr hWN ▸ le_top) (by rw [hR.1]; decide)
  have hWR : W ≤ normalizer (R : Set N) := (le_centralizer_iff.mp hc).trans (centralizer_le_normalizer _)
  have hd5 : 5 ∣ Nat.card (normalizer (R : Set N)) := hW ▸ card_dvd_of_le hWR
  have hpN := (normalizer (R : Set N)).card_mul_index
  rw [← R.card_eq_index_normalizer, hN] at hpN
  have hnR := R.card_dvd_index
  rw [hR.2] at hnR
  have ht : ∀ r ∈ (10 : ℕ).divisors, r ≡ 1 [MOD 3] → r = 1 ∨ r = 10 := by decide
  have hone : Nat.card (Sylow 3 N) = 1 := by
    rcases ht _ (Nat.mem_divisors.mpr ⟨hnR, by decide⟩) (card_sylow_modEq_one 3 N) with h | h
    · exact h
    · rw [h] at hpN; omega
  let : Subsingleton (Sylow 3 N) := Finite.card_le_one_iff_subsingleton.mp hone.le
  have hND : N ≤ normalizer (D : Set G) := by
    have h := le_normalizer_map (H := R.toSubgroup) N.subtype
    rw [normalizer_eq_top_iff.mpr R.normal_of_subsingleton, ← MonoidHom.range_eq_map, N.range_subtype] at h
    exact h
  obtain ⟨Q, hDQ⟩ := (R.isPGroup'.map N.subtype).exists_le_sylow
  have hQ := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 3) (k := 320) hG (by decide)).1
  have hi := (D.subgroupOf Q.toSubgroup).card_mul_index
  rw [Nat.card_congr (subgroupOfEquivOfLe hDQ).toEquiv, hD, hQ] at hi
  have hnorm : (D.subgroupOf Q.toSubgroup).Normal := normal_of_index_eq_minFac_card (by rw [hQ]; exact (show (D.subgroupOf Q.toSubgroup).index = 3 by omega).trans (by decide +kernel : 3 = Nat.minFac (3 ^ 3)))
  have hQD := (normal_subgroupOf_iff_le_normalizer hDQ).mp hnorm
  have hlt : N < normalizer (D : Set G) := lt_of_le_of_ne hND fun he => by
    have hdiv := card_dvd_of_le (he ▸ hQD : Q.toSubgroup ≤ N)
    rw [hQ,hN] at hdiv; exact (by decide : ¬ 27 ∣ 90) hdiv
  have hprop : normalizer (D : Set G) ≠ ⊤ := fun he => by
    let : D.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D with he | he <;> rw [he] at hD
    · rw [card_bot] at hD; contradiction
    · rw [card_top, hG] at hD; contradiction
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom (normalizer (D : Set G))).resolve_left hprop
  have hNM := hlt.trans_le hle
  rcases five_overgroups hG hns P M hM.1 hNM with h | h
  · exact ⟨M, hM, hNM, h.2⟩
  · omega

theorem maximal_cases (hG : Nat.card G = 8640) (hns : ¬ Group.IsSolvable G) (P : Sylow 5 G) :
    (∃ M : Subgroup G, IsCoatom M ∧ normalizer (P : Set G) ≤ M ∧ (M.index = 16 ∨ M.index = 36)) ∨
      (IsCoatom (normalizer (P : Set G)) ∧ Nat.card (normalizer (P : Set G)) = 40) := by
  let N := normalizer (P : Set G)
  obtain ⟨_, hr, hN⟩ := five_structure hG hns P
  have hproper : N ≠ ⊤ := fun h => by
    change Nat.card N = _ at hN
    rw [h,card_top,hG] at hN
    rcases hr with r | r | r <;> rw [r] at hN <;> contradiction
  by_cases hm : IsCoatom N
  · rcases hr with r | r | r
    · exact Or.inl ⟨N,hm,le_rfl,Or.inr (P.card_eq_index_normalizer.symm.trans r)⟩
    · obtain ⟨M,hM,hNM,hi⟩ := exists_index_sixteen_of_ninety_six hG hns P r
      exact Or.inl ⟨M,hM,hNM.le,Or.inl hi⟩
    · exact Or.inr ⟨hm,by rw [hN,r]⟩
  · obtain ⟨M,hM,hNM⟩ := (eq_top_or_exists_le_coatom N).resolve_left hproper
    have hlt : N < M := lt_of_le_of_ne hNM (fun he => hm (he ▸ hM))
    have ht := five_overgroups hG hns P M hM.1 hlt
    exact Or.inl ⟨M,hM,hNM,ht.imp And.right And.right⟩

end Erdos1160.Order8640

#print axioms Erdos1160.Order8640.five_overgroups

#print axioms Erdos1160.Order8640.exists_index_sixteen_of_ninety_six

#print axioms Erdos1160.Order8640.maximal_cases
