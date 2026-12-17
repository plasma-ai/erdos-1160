module

public import Erdos1160.PrimeOrderGeneratorCensus
import all Erdos1160.SimplePrimeGenerationRank

/-! # Generating by prime-order elements when the prime occurs only once -/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

private theorem successor_growth {a b p : ℕ} (ha : 0 < a) (hab : a ∣ b) (hp : p ∣ a)
    (hlo : a * p ≤ b) (hfree : ¬ p * p ∣ b) : a * (p+1) ≤ b := by
  obtain ⟨k, rfl⟩ := hab
  have hk : p ≤ k := Nat.le_of_mul_le_mul_left hlo ha
  have hne : p ≠ k := by
    rintro rfl
    exact hfree (Nat.mul_dvd_mul hp (dvd_refl _))
  exact Nat.mul_le_mul_left _ (by omega)

theorem exists_prime_generators_of_successor_test {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p n k : ℕ} (hp : p.Prime) (hd : p ∣ n) (hfree : ¬ p * p ∣ n) (hg : Nat.card G = n)
    (ht : ∀ d ∈ n.divisors, p ∣ d → d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) →
      d < p * (p+1) ^ k) :
    ∃ T : Finset G, T.card ≤ k+1 ∧ (∀ y ∈ T, orderOf y = p) ∧ closure (T : Set G) = ⊤ := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p (hg ▸ hd)
  have step (j : ℕ) : ∃ T : Finset G, x ∈ T ∧ T.card ≤ j+1 ∧ (∀ y ∈ T, orderOf y = p) ∧
      (closure (T : Set G) = ⊤ ∨ p * (p+1) ^ j ≤ Nat.card (closure (T : Set G))) := by
    induction j with
    | zero =>
      refine ⟨{x}, by simp, by simp, by simpa using hx, Or.inr ?_⟩
      rw [pow_zero, mul_one, Finset.coe_singleton,← zpowers_eq_closure, Nat.card_zpowers, hx]
    | succ j ih =>
      obtain ⟨T, hxT, hT, ho, hs⟩ := ih
      let H := closure (T : Set G)
      by_cases he : H = ⊤
      · exact ⟨T, hxT, hT.trans (by omega), ho, Or.inl he⟩
      obtain ⟨y, hy, hn⟩ := prime_order_outside hp x hx H he
      let U := insert y T
      let K := closure (U : Set G)
      have hHK : H ≤ K := closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))
      have hyK : y ∈ K := subset_closure (mem_insert_self _ _)
      have hpH : p ∣ Nat.card H := hx ▸ H.orderOf_dvd_natCard (subset_closure hxT)
      have hs' := successor_growth Nat.card_pos (card_dvd_of_le hHK) hpH
        (card_mul_prime_le_of_adjoin hp hHK hy hn hyK)
        (fun hd' => hfree (hd'.trans (hg ▸ K.card_subgroup_dvd_card)))
      refine ⟨U, mem_insert_of_mem hxT, (card_insert_le _ _).trans (by omega),?_, Or.inr ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hy
        · exact ho z hz
      · rw [pow_succ,← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ (hs.resolve_left he)).trans hs'
  obtain ⟨T, hxT, hT, ho, hs⟩ := step k
  refine ⟨T, hT, ho,?_⟩
  by_contra he
  let H := closure (T : Set G)
  have hlo := hs.resolve_left he
  have hpH : p ∣ Nat.card H := hx ▸ H.orderOf_dvd_natCard (subset_closure hxT)
  have hlt : Nat.card H < n :=
    (card_lt_of_lt (lt_top_iff_ne_top.mpr he)).trans_eq (card_top.trans hg)
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun hh => he (top_le_iff.mp (hh ▸ H.normalCore_le)))
  have hfac := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hcore, index_bot, hg, H.index_eq_card_div, hg] at hfac
  exact (ht _ (Nat.mem_divisors.mpr ⟨hg ▸ H.card_subgroup_dvd_card, hg ▸ Nat.card_pos.ne'⟩) hpH hlt
    (fun _ => hfac)).not_ge hlo

theorem aut_le_of_successor_generator_choices {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p n k M : ℕ} (hp : p.Prime) (hd : p ∣ n) (hfree : ¬ p * p ∣ n) (hg : Nat.card G = n)
    (ht : ∀ d ∈ n.divisors, p ∣ d → d < n → (n / d ≤ 32 → n ∣ (n / d).factorial) →
      d < p * (p+1) ^ k)
    (hc : Nat.card {x : G // orderOf x = p} ≤ M) : Nat.card (MulAut G) ≤ M ^ (k+1) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, hT, ho, he⟩ := exists_prime_generators_of_successor_test hp hd hfree hg ht
  exact (card_mulAut_le_prime_order_generator_choices T hT ho he
    (exists_prime_orderOf_dvd_card' (G := G) p (hg ▸ hd))).trans (Nat.pow_le_pow_left hc _)

end Erdos1160
