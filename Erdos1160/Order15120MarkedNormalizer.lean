module

public import Erdos1160.Order15120Reduction
import Erdos1160.SylowMarkedTwoGenerators
import Mathlib.GroupTheory.IndexNormal

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Order15120

theorem seven_normalizer_maximal (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 15120)
    (hs : ¬ SmallAction G) (hc : Nat.card (Sylow 7 G) = 120) (P : Sylow 7 G)
    (K : Subgroup G) (hNK : normalizer (P : Set G) < K) : K = ⊤ := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let N := normalizer (P : Set G)
  have hNi : N.index = 120 := P.card_eq_index_normalizer.symm.trans hc
  have hN : Nat.card N = 126 := by
    have h := N.card_mul_index.trans hG
    rw [hNi] at h
    omega
  have hPK : P.toSubgroup ≤ K := Subgroup.le_normalizer.trans hNK.le
  let Q := P.subtype hPK
  have hQ : Nat.card (normalizer (Q : Set K)) = 126 := by
    change Nat.card (normalizer ((P.toSubgroup.subgroupOf K) : Set K)) = 126
    rw [← Subgroup.subgroupOf_normalizer_eq hPK]
    exact (Nat.card_congr (subgroupOfEquivOfLe hNK.le).toEquiv).trans hN
  have hmul := (normalizer (Q : Set K)).card_mul_index
  rw [hQ, ← Q.card_eq_index_normalizer] at hmul
  have hcount : Nat.card (Sylow 7 K) ∣ 120 := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 126)).mp
    have hd := K.card_subgroup_dvd_card
    rw [hG] at hd
    change Nat.card K ∣ 126 * 120 at hd
    rwa [hmul]
  have hlt : 1 < Nat.card (Sylow 7 K) := by
    have h := card_lt_of_lt hNK
    change Nat.card N < Nat.card K at h
    rw [hN, ← hmul] at h
    omega
  have hh := (by decide +kernel : ∀ k ∈ (120 : ℕ).divisors, k ≡ 1 [MOD 7] → 1 < k → 8 ≤ k)
    _ (Nat.mem_divisors.mpr ⟨hcount, by decide⟩) (card_sylow_modEq_one 7 K) hlt
  by_contra hne
  have hi : K.index ≤ 36 := by
    rw [index_eq_card_div, hG, ← hmul]
    exact (Nat.div_le_div_left (by omega : 126 * 8 ≤ 126 * Nat.card (Sylow 7 K)) (by decide)).trans (by decide)
  obtain ⟨j, hj⟩ := exists_embedding_of_simple_subgroup_index K hne rfl
  exact hs (exists_embedding_perm_of_le hi ⟨j,hj⟩)

theorem marked_generator (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 15120)
    (hs : ¬ SmallAction G) (hc : Nat.card (Sylow 7 G) = 120) (P : Sylow 7 G)
    (R : Sylow 3 (normalizer (P : Set G))) :
    ∃ x : G, x ∈ normalizer (R.toSubgroup.map (normalizer (P : Set G)).subtype : Set G) ∧
      x ^ 3 ∈ R.toSubgroup.map (normalizer (P : Set G)).subtype ∧
      normalizer (P : Set G) ⊔ zpowers x = ⊤ := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let N := normalizer (P : Set G)
  let U := R.toSubgroup.map N.subtype
  have hNi : N.index = 120 := P.card_eq_index_normalizer.symm.trans hc
  have hN : Nat.card N = 126 := by
    have h := N.card_mul_index.trans hG
    rw [hNi] at h
    omega
  have hR := (sylow_card_index_of_card_eq_prime_pow_mul R (a := 2) (k := 14) hN (by decide)).1
  have hU : Nat.card U = 9 := (card_map_of_injective N.subtype_injective).trans hR
  obtain ⟨T, hUT⟩ := (IsPGroup.of_card (p := 3) (n := 2) hU).exists_le_sylow
  have hT : Nat.card T = 27 := (sylow_card_index_of_card_eq_prime_pow_mul T (a := 3) (k := 560) hG (by decide)).1
  have hnot : ¬ T.toSubgroup ≤ N := fun h => (by decide : ¬27 ∣ 126) (by simpa only [hT, hN] using card_dvd_of_le h)
  obtain ⟨x, hxT, hxn⟩ := Set.not_subset.mp hnot
  let V := U.subgroupOf T.toSubgroup
  have hV : Nat.card V = 9 := (Nat.card_congr (subgroupOfEquivOfLe hUT).toEquiv).trans hU
  have hi : V.index = 3 := by rw [index_eq_card_div, hT, hV]
  let : V.Normal := V.normal_of_index_eq_minFac_card (by rw [hi, hT]; decide +kernel)
  have hnorm := (normal_subgroupOf_iff_le_normalizer hUT).mp (inferInstanceAs V.Normal)
  have hxV : (⟨x, hxT⟩ : T) ^ 3 ∈ V := (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' V ((⟨x, hxT⟩ : T) ^ 3) = 1
    rw [map_pow]
    have hcard : Nat.card (T ⧸ V) = 3 := V.index_eq_card.symm.trans hi
    simpa only [hcard] using (pow_card_eq_one' (x := QuotientGroup.mk' V (⟨x, hxT⟩ : T))))
  refine ⟨x, hnorm hxT, hxV, seven_normalizer_maximal G hG hs hc P _ ?_⟩
  refine lt_of_le_of_ne le_sup_left (fun he => hxn ?_)
  change x ∈ N
  change N = N ⊔ zpowers x at he
  rw [he]
  exact (show zpowers x ≤ N ⊔ zpowers x from le_sup_right) (mem_zpowers x)

end Erdos1160.Order15120
