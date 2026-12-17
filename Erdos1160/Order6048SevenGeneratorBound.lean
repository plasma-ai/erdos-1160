module

public import Erdos1160.PrimeOrderGeneratorCensus
import all Erdos1160.SimplePrimeGenerationRank
import Erdos1160.Order7920FixedSylow
import Erdos1160.SeedThirteenPrimeSocleDivisors
import all Erdos1160.PrimeSylowNormalizerIncidence

/-! # Seven-element generator choices at order 6048 -/

@[expose] public section

open Subgroup MulAction Finset Erdos1160.SeedThirteen

namespace Erdos1160

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem exists_generators_of_prime_order_actual_test {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p r : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card G) (hr : 0 < r)
    (ht : ∀ H : Subgroup G, H ≠ ⊤ → (∃ z ∈ H, orderOf z = p) → Nat.card H < p ^ r) :
    ∃ T : Finset G, T.card ≤ r ∧ (∀ x ∈ T, orderOf x = p) ∧ closure (T : Set G) = ⊤ := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hd
  have step (k : ℕ) : ∃ T : Finset G, T.card ≤ k ∧ (∀ y ∈ T, orderOf y = p) ∧
      (closure (T : Set G) = ⊤ ∨ p ^ k ≤ Nat.card (closure (T : Set G))) := by
    induction k with
    | zero => exact ⟨∅, by simp, by simp, Or.inr (by simp)⟩
    | succ k ih =>
      obtain ⟨T, hT, ho, hs⟩ := ih
      let H := closure (T : Set G)
      by_cases he : H = ⊤
      · exact ⟨T, hT.trans (Nat.le_succ _), ho, Or.inl he⟩
      obtain ⟨y, hy, hn⟩ := prime_order_outside hp x hx H he
      let U := insert y T
      let K := closure (U : Set G)
      have hHK : H ≤ K := closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
      have hK : y ∈ K := subset_closure (mem_insert_self _ _)
      refine ⟨U, (card_insert_le _ _).trans (by omega), ?_, Or.inr ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | h
        · exact hy
        · exact ho _ h
      · rw [pow_succ]
        exact (Nat.mul_le_mul_right p (hs.resolve_left he)).trans (card_mul_prime_le_of_adjoin hp hHK hy hn hK)
  obtain ⟨T, hT, ho, hs⟩ := step r
  refine ⟨T, hT, ho, ?_⟩
  by_contra he
  let H := closure (T : Set G)
  have hlow := hs.resolve_left he
  have hTne : T.Nonempty := by
    by_contra! hnil
    rw [hnil] at hlow
    simp only [coe_empty, Subgroup.closure_empty, card_bot] at hlow
    exact (not_le_of_gt (one_lt_pow₀ hp.one_lt hr.ne')) hlow
  obtain ⟨z, hz⟩ := hTne
  exact (ht H he ⟨z,subset_closure hz,ho z hz⟩).not_ge hlow

namespace SeedFourteen

theorem card_mulAut_order6048_le (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 6048)
    (hns : ¬ Group.IsSolvable G) : Nat.card (MulAut G) ≤ 1728 ^ 3 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P₀ : Sylow 7 G := default
  have hnt := actual_incidence_conditions 3 (by decide : 2 < 6048) hG
    (by decide : 6048 = 7 * 864) (by decide) hns P₀
  have hc : ∀ d ∈ (864 : ℕ).divisors, primeSylowIncidenceConditions 3 6048 7 d → d ≤ 36 ∨ d = 288 := by decide +kernel
  have hcard (Q : Sylow 7 G) : Nat.card Q = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 864) hG (by decide)).1
  have hx := card_prime_order_elements_le_sylow_mul hcard
  have hd : 7 ∣ Nat.card G := hG ▸ (by decide : 7 ∣ 6048)
  have hE := exists_prime_orderOf_dvd_card' (G := G) 7 hd
  rcases hc _ hnt.2.2.1 hnt.2.2.2 with h | h
  · obtain ⟨T,hT,ho,he⟩ := exists_generators_of_prime_order_test Nat.prime_seven hd hG
      (by decide : 0 < 4) (by rw [← socleFactoredDivisors_eq]; decide +kernel)
    have hle := card_mulAut_le_prime_order_generator_choices T hT ho he hE
    have hb : Nat.card {z : G // orderOf z = 7} ≤ 216 := by omega
    exact hle.trans ((Nat.pow_le_pow_left hb 4).trans (by decide))
  obtain ⟨T,hT,ho,he⟩ := exists_generators_of_prime_order_actual_test Nat.prime_seven hd
    (by decide : 0 < 3) (by
      rintro H hH ⟨z,hz,ho⟩
      let P := (IsPGroup.of_card (p := 7) (n := 1) ((Nat.card_zpowers z).trans ho)).toSylow
        (show ¬ 7 ∣ (zpowers z).index by rw [index_eq_card_div,hG,Nat.card_zpowers,ho]; decide)
      let X := G ⧸ H
      let o : X := QuotientGroup.mk 1
      have hPH : P.toSubgroup ≤ H := zpowers_le.mpr hz
      have hfix : o ∈ fixedPoints P X := by
        apply mem_fixedPoints.mpr
        intro a
        change QuotientGroup.mk ((a : G) * 1) = (QuotientGroup.mk 1 : X)
        rw [mul_one]
        exact QuotientGroup.eq.mpr (by simpa using H.inv_mem (hPH a.property))
      have hf := Order7920.fixedPoints_card_dvd_normalizer P o hfix
      have hm := (normalizer (P : Set G)).card_mul_index
      rw [← P.card_eq_index_normalizer,h,hG] at hm
      have h21 : Nat.card (normalizer (P : Set G)) = 21 := by omega
      rw [h21] at hf
      have hmod := P.isPGroup'.card_modEq_card_fixedPoints X
      change H.index ≡ Nat.card (fixedPoints P X) [MOD 7] at hmod
      have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
        (fun ht => hH (top_le_iff.mp (ht ▸ H.normalCore_le)))
      have hfac := card_core_quotient_dvd_factorial H
      rw [← index_eq_card,hcore,index_bot,hG,index_eq_card_div,hG] at hfac
      rw [index_eq_card_div,hG] at hmod
      have hdiv : Nat.card H ∣ 6048 := hG ▸ H.card_subgroup_dvd_card
      have h7 : 7 ∣ Nat.card H := hcard P ▸ card_dvd_of_le hPH
      have hlt := (card_lt_of_lt (lt_top_iff_ne_top.mpr hH)).trans_eq (card_top.trans hG)
      have ht : ∀ d ∈ socleFactoredDivisors 6048, 7 ∣ d → d < 6048 →
          (6048/d ≤ 32 → 6048 ∣ (6048/d).factorial) →
          ∀ k ∈ (21 : ℕ).divisors, 6048/d ≡ k [MOD 7] → d < 7 ^ 3 := by decide +kernel
      exact ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hdiv,by decide⟩) h7 hlt (fun _ => hfac)
        _ (Nat.mem_divisors.mpr ⟨hf,by decide⟩) hmod)
  have hb : Nat.card {z : G // orderOf z = 7} ≤ 1728 := by rw [h] at hx; exact hx
  exact (card_mulAut_le_prime_order_generator_choices T hT ho he hE).trans (Nat.pow_le_pow_left hb 3)

end SeedFourteen

end Erdos1160
