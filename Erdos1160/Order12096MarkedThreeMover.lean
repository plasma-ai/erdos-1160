module

public import Erdos1160.Order12096SylowSeven
import Erdos1160.SeedThirteenPrimeSocleDivisors
import all Erdos1160.SimplePrimeGenerationRank
import all Erdos1160.PrimeSylowNormalizerIncidence

/-! # Generation by a marked seven-normalizer and a three-local mover -/

@[expose] public section

open Subgroup Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem maximal_card (G : FiniteGrp.{0}) [IsSimpleGroup G] (hg : Nat.card G = 12096)
    (hn : ¬ Group.IsSolvable G) (P : Sylow 7 G) {H : Subgroup G} (hH : IsCoatom H)
    (hNH : normalizer (P : Set G) ≤ H) : Nat.card H ∈ ({42,336} : Finset ℕ) := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 42 := by
    have hm := N.card_mul_index
    rw [← P.card_eq_index_normalizer,simple_order12096_sylow_sevens G hg hn,hg] at hm
    omega
  let R := P.subtype (P.le_normalizer.trans hNH)
  have hnR : normalizer (R : Set H) = N.subgroupOf H := (subgroupOf_normalizer_eq (P.le_normalizer.trans hNH)).symm
  have hc : Nat.card (normalizer (R : Set H)) = Nat.card N := by
    rw [hnR]
    exact Nat.card_congr (subgroupOfEquivOfLe hNH).toEquiv
  have hR := (normalizer (R : Set H)).card_mul_index
  rw [← R.card_eq_index_normalizer,hc] at hR
  have hdiv : Nat.card H ∣ 12096 := hg ▸ H.card_subgroup_dvd_card
  have hidx : 12096 ∣ H.index.factorial := by
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
      (fun ht => hH.1 (top_le_iff.mp (ht ▸ H.normalCore_le)))
    have hf := card_core_quotient_dvd_factorial H
    rwa [← Subgroup.index_eq_card, hcore, Subgroup.index_bot, hg] at hf
  have hmin : 8 < H.index := by
    by_contra! he
    exact (by decide : ¬ 12096 ∣ Nat.factorial 8) (hidx.trans (Nat.factorial_dvd_factorial he))
  have hmul := H.card_mul_index
  rw [hg] at hmul
  have small := (Nat.mul_le_mul_left (Nat.card H) hmin)
  rw [hmul] at small
  have test : ∀ d ∈ socleFactoredDivisors 12096, d * 9 ≤ 12096 →
      ∀ m ∈ ({42} : Finset ℕ), m ∣ d → d / m ≡ 1 [MOD 7] → d ∈ ({42,336} : Finset ℕ) := by decide +kernel
  have hn0 : Nat.card N ≠ 0 := Nat.card_pos.ne'
  have hq : Nat.card H / Nat.card N = Nat.card (Sylow 7 H) := by
    rw [← hR, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn0)]
  exact test _ (socleFactoredDivisors_eq 12096 ▸ Nat.mem_divisors.mpr ⟨hdiv,by decide⟩)
    small _ (by rw [hN]; decide) (card_dvd_of_le hNH) (hq ▸ card_sylow_modEq_one 7 H)

theorem order12096_marked_three_mover (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 12096)
    (hns : ¬ Group.IsSolvable G) (P : Sylow 7 G) (R : Subgroup G) (hR : Nat.card R = 3)
    (hRN : R ≤ normalizer (P : Set G)) :
    (∃ y : G, y ∈ centralizer (R : Set G) ∧ normalizer (P : Set G) ⊔ zpowers y = ⊤) ∧
      ¬ normalizer (P : Set G) ≤ normalizer (R : Set G) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := normalizer (P : Set G)
  have hp := IsPGroup.of_card (p := 3) (n := 1) hR
  obtain ⟨T,hRT⟩ := hp.exists_le_sylow
  have hT : Nat.card T = 27 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 448) hG (by decide)).1
  let R' := R.subgroupOf T.toSubgroup
  have hR' : Nat.card R' = 3 := (Nat.card_congr (subgroupOfEquivOfLe hRT).toEquiv).trans hR
  have hproper : R' < ⊤ := lt_of_le_of_ne le_top fun he => by rw [he,card_top,hT] at hR'; contradiction
  let : Group.IsNilpotent T := T.isPGroup'.isNilpotent
  let V := normalizer (R' : Set T)
  have hl : R' < V := Group.normalizerCondition_of_isNilpotent R' hproper
  obtain ⟨y,hy,hyout⟩ := IsConcreteLE.exists_of_lt hl
  let j := R'.normalizerMonoidHom
  let : IsCyclic R' := isCyclic_of_prime_card hR'
  have ha : Nat.card (MulAut R') = 2 := by rw [IsCyclic.card_mulAut,hR']; decide
  have hdiv := j.range.card_subgroup_dvd_card
  rw [ha] at hdiv
  have hp' := ((T.isPGroup'.to_subgroup V).of_surjective j.rangeRestrict j.rangeRestrict_surjective).card_eq_or_dvd
  have h1 : Nat.card j.range = 1 := hp'.resolve_right (fun h => (by decide : ¬ 3 ∣ 2) (h.trans hdiv))
  have hj : j ⟨y,hy⟩ = 1 := by
    have hmem : j ⟨y,hy⟩ ∈ j.range := ⟨_,rfl⟩
    rwa [j.range.eq_bot_of_card_eq h1, mem_bot] at hmem
  have hC : (y : G) ∈ centralizer (R : Set G) := by
    intro z hz
    let v : R' := ⟨⟨z,hRT hz⟩,hz⟩
    have h := congrArg (fun f : MulAut R' => ((f v : R').val : G)) hj
    change y.val * z * y.val⁻¹ = z at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  let W := R ⊔ zpowers (y : G)
  have hWT : W ≤ T.toSubgroup := sup_le hRT (zpowers_le.mpr y.property)
  have hWbig : 3 < Nat.card W := hR ▸ card_lt_of_lt (lt_of_le_of_ne (show R ≤ W from le_sup_left) (fun he =>
    hyout (show y.val ∈ R from he ▸ (show y.val ∈ W from (show zpowers (y : G) ≤ W from le_sup_right) (mem_zpowers _)))))
  have hpW := T.isPGroup'.of_injective _ (Subgroup.inclusion_injective hWT)
  obtain ⟨k,hk⟩ := hpW.exists_card_eq
  have h9 : 9 ∣ Nat.card W := hk ▸ pow_dvd_pow 3 (show 2 ≤ k by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show k ≤ 1 by omega)
    omega)
  have hgen : N ⊔ zpowers (y : G) = ⊤ := by
    by_contra he
    obtain ⟨H,hH,hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left he
    have hc := maximal_card G hG hns P hH ((show N ≤ N ⊔ zpowers (y : G) from le_sup_left).trans hle)
    have hbad := h9.trans (card_dvd_of_le ((sup_le_sup_right hRN _).trans hle))
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with hc | hc <;> rw [hc] at hbad <;> norm_num at hbad
  refine ⟨⟨y,hC,hgen⟩,?_⟩
  intro he
  have ht := top_le_iff.mp (hgen ▸ sup_le he (zpowers_le.mpr (centralizer_le_normalizer _ hC)))
  let : R.Normal := normalizer_eq_top_iff.mp ht
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with he | he
  · rw [he,card_bot] at hR; contradiction
  · rw [he,card_top,hG] at hR; contradiction

end Erdos1160.SeedFourteen
