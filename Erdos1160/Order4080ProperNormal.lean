module

public import Erdos1160.NormalPrime
import Erdos1160.NormalPrimeActionDivisors
import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.PrimeActionConjugacy
import Erdos1160.OrderTwoHundredFortyRestricted
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.CumulativeTenPrimeTransfer
import all Erdos1160.SolvableOrderFourHundredEighty
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Nonsimple groups at order 4080
-/

@[expose] public section

namespace Erdos1160

private theorem seventeen_not_dvd_aut {K : Type*} [Group K] [Finite K] (hk : Nat.card K ∣ 240) :
    ¬ 17 ∣ Nat.card (MulAut K) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Finite (MulAut K) := Finite.of_injective (fun a : MulAut K => (a : K → K)) DFunLike.coe_injective
  have test : ∀ d ∈ (240 : ℕ).divisors,
      (∏ q ∈ d.primeFactors, sylowLinearBound 17 q (d.factorization q)) ≤ 1 := by decide +kernel
  let S : Sylow 17 (MulAut K) := default
  have h := card_sylow_mulAut_le_prod_linear_of_not_dvd_card
    (fun hd => (by decide : ¬ 17 ∣ 240) (hd.trans hk)) S
  have hh := h.trans (test _ (Nat.mem_divisors.mpr ⟨hk, by decide⟩))
  intro hd
  exact (by decide : ¬ 17 ≤ 1) ((Nat.le_of_dvd Nat.card_pos (S.dvd_card_of_dvd_card hd)).trans hh)

private theorem normal_seventeen_of_complement {G : Type} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hk : Nat.card K ∣ 240) (hG : Nat.card G = 17 * Nat.card K) :
    HasNormalPrime 17 (FiniteGrp.of G) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let P : Sylow 17 G := default
  have hc : ¬ 17 ∣ Nat.card K := fun h => (by decide : ¬ 17 ∣ 240) (h.trans hk)
  have hP : Nat.card P = 17 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) hG hc).1
  have hcomp : K.IsComplement' P.toSubgroup :=
    Subgroup.isComplement'_of_coprime (by rw [hP, hG, Nat.mul_comm])
      (by rw [hP]; exact ((Fact.out : Nat.Prime 17).coprime_iff_not_dvd.mpr hc).symm)
  have hPN : P.toSubgroup ≤ Subgroup.normalizer (K : Set G) := K.normalizer_eq_top ▸ le_top
  let f := K.normalizerMonoidHom.comp (Subgroup.inclusion hPN)
  have hf : f = 1 := prime_action_eq_one_of_not_dvd hP (seventeen_not_dvd_aut hk) f
  have hcP : P.toSubgroup ≤ Subgroup.centralizer (K : Set G) := by
    intro x hx
    have hh : (⟨x, hPN hx⟩ : Subgroup.normalizer (K : Set G)) ∈ K.normalizerMonoidHom.ker :=
      MonoidHom.mem_ker.mpr (DFunLike.congr_fun hf ⟨x, hx⟩)
    rwa [Subgroup.normalizerMonoidHom_ker] at hh
  have hn := (Subgroup.le_centralizer_iff.mp hcP).trans (Subgroup.centralizer_le_normalizer _)
  exact ⟨P.toSubgroup, Subgroup.normalizer_eq_top_iff.mp
    (top_unique (hcomp.sup_eq_top ▸ sup_le hn Subgroup.le_normalizer)), hP⟩

private theorem normal_seventeen_of_proper_divisor {G : Type} [Group G] [Finite G]
    (hd : Nat.card G ∣ 4080) (hlt : Nat.card G < 4080) (hp : 17 ∣ Nat.card G) :
    HasNormalPrime 17 (FiniteGrp.of G) := by
  obtain ⟨m, hm⟩ := hp
  have hmd : m ∣ 240 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 17) (hm ▸ hd)
  have hmpos : 0 < m := by have hh := Nat.card_pos (α := G); omega
  have hmlt : m < 240 := by omega
  have hc : Nat.Coprime 17 m := (by decide : Nat.Prime 17).coprime_iff_not_dvd.mpr
    (fun h => (by decide : ¬ 17 ∣ 240) (h.trans hmd))
  have test : ∀ m ∈ (240 : ℕ).divisors, m < 240 → ∀ d ∈ m.divisors, d ≡ 1 [MOD 17] →
      d = 1 ∨ (17 * (m / d)).Coprime 16 := by decide +kernel
  rcases normal_prime_or_normal_complement_of_sylow_count (by decide : Nat.Prime 17)
    hmpos hc (fun d h c => test m (Nat.mem_divisors.mpr ⟨hmd, by decide⟩) hmlt _
      (Nat.mem_divisors.mpr ⟨h, hmpos.ne'⟩) c) hm with h | ⟨K, hn, hK⟩
  · exact h
  · let : K.Normal := hn
    exact normal_seventeen_of_complement K (by simpa only [hK] using hmd) (by simpa only [hK] using hm)

private theorem normal_seventeen_of_proper_normal {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 4080) (K : Subgroup G) [K.Normal] (hlt : Nat.card K < 4080)
    (hp : 17 ∣ Nat.card K) : HasNormalPrime 17 (FiniteGrp.of G) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hd := hG ▸ K.card_subgroup_dvd_card
  obtain ⟨R, hn, hR⟩ : ∃ R : Subgroup K, R.Normal ∧ Nat.card R = 17 :=
    normal_seventeen_of_proper_divisor hd hlt hp
  have test : ∀ d ∈ (4080 : ℕ).divisors, 17 ∣ d → 17 ^ d.factorization 17 = 17 := by decide +kernel
  let S : Sylow 17 K := Sylow.ofCard R (hR.trans (test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hp).symm)
  let : R.Characteristic := S.characteristic_of_normal hn
  have hnormal : (R.map K.subtype).Normal := ConjAct.normal_of_characteristic_of_normal
  exact ⟨R.map K.subtype, hnormal, (Subgroup.card_map_of_injective K.subtype_injective).trans hR⟩

/-- Every nonsimple group of order 4080 has a normal subgroup of order seventeen. -/
theorem hasNormalPrime_seventeen_of_order4080_not_simple (G : FiniteGrp.{0})
    (hG : Nat.card G = 4080) (hs : ¬ IsSimpleGroup G) : HasNormalPrime 17 G := by
  classical
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  obtain ⟨K, hn, hb, ht⟩ : ∃ K : Subgroup G, K.Normal ∧ K ≠ ⊥ ∧ K ≠ ⊤ := by
    by_contra hh
    exact hs ⟨fun K hK => by
      by_contra h
      push Not at h
      exact hh ⟨K, hK, h.1, h.2⟩⟩
  let : K.Normal := hn
  have hd : Nat.card K ∣ 4080 := hG ▸ K.card_subgroup_dvd_card
  have hlt : Nat.card K < 4080 := by
    rw [← hG, ← K.card_mul_index]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (Subgroup.one_lt_index_of_ne_top ht)
  by_cases hp : 17 ∣ Nat.card K
  · exact normal_seventeen_of_proper_normal hG K hlt hp
  have hQ := K.card_mul_index
  rw [K.index_eq_card, hG] at hQ
  have hQp : 17 ∣ Nat.card (G ⧸ K) :=
    ((by decide : Nat.Prime 17).dvd_mul.mp (hQ.symm ▸ (by decide : 17 ∣ 4080))).resolve_left hp
  have hQlt : Nat.card (G ⧸ K) < 4080 := by
    rw [← hG, Subgroup.card_eq_card_quotient_mul_card_subgroup K]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (K.one_lt_card_iff_ne_bot.mpr hb)
  obtain ⟨T, hTn, hT⟩ := normal_seventeen_of_proper_divisor
    (G := G ⧸ K) (hG ▸ K.card_quotient_dvd_card) hQlt hQp
  let L := T.comap (QuotientGroup.mk' K)
  let : L.Normal := hTn.comap _
  have hL : Nat.card L = Nat.card K * 17 := (card_quotient_preimage K T).trans (congrArg _ hT)
  by_cases hfull : Nat.card L = 4080
  · have hk : Nat.card K = 240 := by omega
    exact normal_seventeen_of_complement K (by rw [hk]) (by rw [hk, hG])
  · apply normal_seventeen_of_proper_normal hG L
    · exact lt_of_le_of_ne (Nat.le_of_dvd (by decide) (hG ▸ L.card_subgroup_dvd_card)) hfull
    · rw [hL]
      exact dvd_mul_left _ _

/-- The normal-seventeen family costs at most sixteen actions per order-240 quotient. -/
theorem gWith_order4080_normal_seventeen_le : gWith (HasNormalPrime 17) 4080 ≤ 11408 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have test : ∀ d ∈ (240 : ℕ).divisors, (∀ r ∈ d.primeFactors, r ∣ 17 - 1) → d ≤ 16 := by decide +kernel
  exact (normal_prime_classes_le_of_actions_le 17 240 16 (by decide)
    (card_actions_on_prime_le_of_divisor_bound test)).trans (Nat.mul_le_mul_left 16 g_two_hundred_forty_le_713)

theorem gWith_order4080_not_simple_le : gWith (fun G => ¬ IsSimpleGroup G) 4080 ≤ 11408 :=
  (Higman.gWith_le_of_order_cover hasNormalPrime_seventeen_of_order4080_not_simple).trans
    gWith_order4080_normal_seventeen_le

end Erdos1160
