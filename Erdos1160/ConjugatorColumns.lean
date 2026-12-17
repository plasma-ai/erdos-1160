module

public import Erdos1160.PrimeAverageFourier

import all Erdos1160.CyclicSylowInverseFusion

/-! # Column orthogonality averaged over the centralizer complement -/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.CharacterRows

variable {G : Type} [Group G] [Fintype G]

private theorem sum_conjugators [DecidableEq G] (x y : G) :
    ∑ χ : Irr G, χ x * starRingEnd ℂ (χ y) =
      ∑ g : G, if MulAut.conj g x = y then (1 : ℂ) else 0 := by
  classical
  rw [Irr.second_orthogonality]
  by_cases h : IsConj x y
  · rw [ite_eq_left h]
    obtain ⟨b, rfl⟩ := isConj_iff.mp h
    rw [← Equiv.sum_comp (Equiv.mulLeft b)]
    have he (g : G) :
        MulAut.conj (Equiv.mulLeft b g) x = b * x * b⁻¹ ↔
          g ∈ centralizer ({x} : Set G) := by
      change b * g * x * (b * g)⁻¹ = b * x * b⁻¹ ↔ _
      rw [mul_inv_rev, mul_assoc b g x, ← mul_assoc, mul_right_cancel_iff,
        mul_assoc, mul_left_cancel_iff, mul_inv_eq_iff_eq_mul,
        mem_centralizer_singleton_iff]
    simp_rw [he]
    rw [← sum_filter, sum_const, card_filter, nsmul_eq_mul, mul_one]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  · rw [ite_eq_right h]
    symm
    exact sum_eq_zero fun g _ => ite_eq_right fun he => h (isConj_iff.mpr ⟨g, he⟩)

variable {p : ℕ} [Fact p.Prime]

local notation "R" => ZMod p

omit [Fintype G] in
private theorem extract_power (K : Subgroup G) (hc : ¬ p ∣ Nat.card K)
    (x : G) (hx : orderOf x = p) (hcomm : ∀ k : K, Commute x k.val) :
    ∃ u : ℕ, ∀ (a : R) (k : K), (x ^ a.val * k.val) ^ u = x ^ a.val := by
  let z := (Nat.card K : R)⁻¹
  have hz : Nat.card K * z.val ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_one]
    exact mul_inv_cancel₀ (fun h => hc ((ZMod.natCast_eq_zero_iff _ _).mp h))
  refine ⟨Nat.card K * z.val, fun a k => ?_⟩
  rw [pow_mul, ((hcomm k).pow_left a.val).mul_pow,
    orderOf_dvd_iff_pow_eq_one.mp (K.orderOf_dvd_natCard k.property), mul_one,
    ← pow_mul, ← pow_mul]
  apply pow_eq_pow_iff_modEq.mpr
  rw [hx]
  simpa using hz.mul_left a.val

variable (P K : Subgroup G) [Fintype K]

private theorem coset_conjugators [DecidableEq G] (hP : Nat.card P = p)
    (hN : ∀ g ∈ normalizer (P : Set G), ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (x : G) (hxP : x ∈ P) (hx : orderOf x = p) {u : ℕ}
    (hu : ∀ (a : R) (k : K), (x ^ a.val * k.val) ^ u = x ^ a.val)
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (k : K) (g : G) :
    ∑ l : K, (if MulAut.conj g (x ^ a.val * k.val) = x ^ b.val * l.val then (1 : ℂ) else 0) =
      if MulAut.conj g (x ^ a.val) = x ^ b.val then (1 : ℂ) else 0 := by
  by_cases hg : MulAut.conj g (x ^ a.val) = x ^ b.val
  · rw [ite_eq_left hg]
    have hgn : g ∈ normalizer (P : Set G) := by
      apply mem_normalizer_iff_map_conj_eq.mpr
      rw [← power_generates P hP x hxP hx a ha, MonoidHom.map_zpowers]
      exact (congrArg zpowers hg).trans ((power_generates P hP x hxP hx b hb).trans
        (power_generates P hP x hxP hx a ha).symm)
    let l₀ : K := ⟨MulAut.conj g k.val, hN g hgn k.val k.property⟩
    have he (l : K) : MulAut.conj g (x ^ a.val * k.val) = x ^ b.val * l.val ↔ l₀ = l := by
      rw [map_mul, hg, mul_left_cancel_iff]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp_rw [he]
    simp
  · rw [ite_eq_right hg]
    apply sum_eq_zero
    intro l _
    apply ite_eq_right
    intro he
    apply hg
    calc
      _ = MulAut.conj g ((x ^ a.val * k.val) ^ u) := by rw [hu]
      _ = _ := by rw [map_pow, he, hu]

private theorem coset_columns (hP : Nat.card P = p)
    (hN : ∀ g ∈ normalizer (P : Set G), ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (x : G) (hxP : x ∈ P) (hx : orderOf x = p) {u : ℕ}
    (hu : ∀ (a : R) (k : K), (x ^ a.val * k.val) ^ u = x ^ a.val)
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (k : K) :
    ∑ l : K, ∑ χ : Irr G, χ (x ^ a.val * k.val) * starRingEnd ℂ (χ (x ^ b.val * l.val)) =
      ∑ χ : Irr G, χ (x ^ a.val) * starRingEnd ℂ (χ (x ^ b.val)) := by
  classical
  simp_rw [sum_conjugators]
  rw [sum_comm]
  exact sum_congr rfl fun g _ => coset_conjugators P K hP hN x hxP hx hu ha hb k g

/-- On nonidentity powers, averaging on the complement divides the inner
product of two columns by the order of that complement. -/
theorem average_column_inner (hP : Nat.card P = p) (hc : ¬ p ∣ Nat.card K)
    (hN : ∀ g ∈ normalizer (P : Set G), ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    (x : G) (hxP : x ∈ P) (hx : orderOf x = p) (hcomm : ∀ k : K, Commute x k.val)
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ χ : Irr G, averageColumn K x χ a * starRingEnd ℂ (averageColumn K x χ b) =
      (Nat.card K : ℂ)⁻¹ * ∑ χ : Irr G, χ (x ^ a.val) * starRingEnd ℂ (χ (x ^ b.val)) := by
  obtain ⟨u, hu⟩ := extract_power K hc x hx hcomm
  have hh := coset_columns P K hP hN x hxP hx hu ha hb
  simp only [averageColumn, map_mul, map_inv₀, map_natCast, map_sum]
  simp_rw [mul_mul_mul_comm (Nat.card K : ℂ)⁻¹ _ (Nat.card K : ℂ)⁻¹, ← mul_sum]
  rw [mul_assoc]
  congr 1
  conv_lhs =>
    rhs
    simp only [sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
  have he (k : K) : ∑ χ : Irr G, ∑ l : K,
      χ (x ^ a.val * k.val) * starRingEnd ℂ (χ (x ^ b.val * l.val)) =
        ∑ χ : Irr G, χ (x ^ a.val) * starRingEnd ℂ (χ (x ^ b.val)) :=
    sum_comm.trans (hh k)
  simp only [he, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  have hk : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp

/-- The degree column is orthogonal to each nonidentity averaged column. -/
theorem average_column_degree (hc : ¬ p ∣ Nat.card K)
    (x : G) (hx : orderOf x = p) (hcomm : ∀ k : K, Commute x k.val)
    {a : R} (ha : a ≠ 0) :
    ∑ χ : Irr G, (χ.degreeNat : ℂ) * averageColumn K x χ a = 0 := by
  classical
  obtain ⟨u, hu⟩ := extract_power K hc x hx hcomm
  simp_rw [averageColumn, mul_left_comm _ (Nat.card K : ℂ)⁻¹, ← mul_sum]
  apply mul_eq_zero_of_right
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  have hnc : ¬ IsConj (x ^ a.val * k.val) 1 := by
    intro h
    apply ha
    apply power_injective x hx
    dsimp only
    rw [← hu a k, isConj_one_left.mp h]
    simp
  have h := Irr.second_orthogonality (x ^ a.val * k.val) 1
  simp only [ite_eq_right hnc, Irr.degreeNat_spec, map_natCast] at h
  simpa only [mul_comm] using h

end Erdos1160.CharacterRows
