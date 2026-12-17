module

public import Erdos1160.SylowCore

/-! # A unique prime subgroup preserved by conjugation -/

@[expose] public section

open Subgroup

namespace Erdos1160.UniquePrime

variable {G : Type} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]

private theorem unique (K : Subgroup G) {a : ℕ} (hk : Nat.card K = p * a) (ha : ¬ p ∣ a)
    (hcheck : ∀ r ∈ a.divisors, r ≡ 1 [MOD p] → r = 1) :
    ∃ R : Subgroup G, Nat.card R = p ∧
      ∀ x : G, x ∈ K → orderOf x = p → R = zpowers x := by
  let U : Sylow p K := default
  obtain ⟨hu, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul U
    (a := 1) (k := a) (by rw [pow_one, hk]) ha
  rw [pow_one] at hu
  have hcount : Nat.card (Sylow p K) = 1 := by
    exact hcheck _ (Nat.mem_divisors.mpr ⟨hi ▸ U.card_dvd_index,
      hi ▸ U.toSubgroup.index_ne_zero_of_finite⟩)
      (card_sylow_modEq_one p K)
  let R := U.toSubgroup.map K.subtype
  have hR : Nat.card R = p := (card_map_of_injective K.subtype_injective).trans hu
  refine ⟨R, hR, fun x hx ho => ?_⟩
  let y : K := ⟨x, hx⟩
  have hy : Nat.card (zpowers y) = p ^ 1 := by
    rw [Nat.card_zpowers, ← Subgroup.orderOf_coe y, pow_one]
    exact ho
  obtain ⟨V, hV⟩ := (IsPGroup.of_card hy).exists_le_sylow
  have hvu : V = U := (Nat.card_eq_one_iff_unique.mp hcount).1.elim _ _
  subst V
  refine (eq_of_le_of_card_ge (zpowers_le.mpr (show x ∈ R from
    ⟨y, hV (mem_zpowers y), rfl⟩)) ?_).symm
  rw [Nat.card_zpowers, ho, hR]


theorem normalized_subgroup (H K : Subgroup G) {a : ℕ} (hk : Nat.card K = p * a) (ha : ¬ p ∣ a)
    (hcheck : ∀ r ∈ a.divisors, r ≡ 1 [MOD p] → r = 1)
    (hstable : ∀ g ∈ H, ∀ x ∈ K, orderOf x = p → g * x * g⁻¹ ∈ K) :
    ∃ R : Subgroup G, Nat.card R = p ∧ H ≤ Subgroup.normalizer (R : Set G) := by
  obtain ⟨R, hr, hR⟩ := unique K hk ha hcheck
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) p (by rw [hk]; exact dvd_mul_right _ _)
  have ho := (Subgroup.orderOf_coe x).trans hx
  refine ⟨R, hr, fun g hg => ?_⟩
  apply mem_normalizer_iff_map_conj_eq.mpr
  conv_lhs => rw [hR _ x.property ho, MonoidHom.map_zpowers]
  exact (hR _ (hstable g hg x.val x.property ho) (((MulAut.conj g).orderOf_eq x.val).trans ho)).symm

end Erdos1160.UniquePrime
