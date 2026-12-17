module

public import Erdos1160.KleinReal
import Mathlib.Tactic.Ring

/-! # Inner product bounds for the signed characters of distinct degrees -/

@[expose] public section

open Finset

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G] {b : Irr G → ℤ} {χ ψ : Irr G}

theorem signed_product (hc : ∀ x, column b x = 4 ∨ column b x = 0)
    (hχ : ∀ x, starRingEnd ℂ (χ x) = χ x) (hψ : ∀ x, starRingEnd ℂ (ψ x) = ψ x)
    (hs : b χ ^ 2 = 1) (ht : b ψ ^ 2 = 1) (he : b Irr.one = 1) :
    ∃ z : ℤ, restrictedProduct (realColumn b) (signedTrace b χ) (signedTrace b ψ) =
      (Nat.card G : ℝ) * z := by
  obtain ⟨z, hz⟩ := product_integral b χ ψ
  have hprod : ∑ x, realColumn b x * (signedTrace b χ x * signedTrace b ψ x) =
      (Nat.card G : ℝ) * ((b χ * b ψ * z : ℤ) : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_mul, realColumn_cast hc, signedTrace_cast hχ, signedTrace_cast hψ]
    simp_rw [hχ] at hz
    push_cast
    rw [mul_left_comm, ← hz, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hsum : ∑ x, realColumn b x = (Nat.card G : ℝ) := by
    have h := signedTrace_sum hc (χ := Irr.one) (by simp) (by rw [he, one_pow])
    simpa [signedTrace, he] using h
  refine ⟨b χ * b ψ * z - 1, ?_⟩
  unfold restrictedProduct
  have heq (r x y : ℝ) : r * ((x - 1) * (y - 1)) = r * (x * y) - r * x - r * y + r := by ring
  simp_rw [heq]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, hprod, signedTrace_sum hc hχ hs,
    signedTrace_sum hc hψ ht, hsum]
  push_cast
  ring

open scoped Classical in
private theorem orthogonality (b : Irr G → ℤ) (hχ : ∀ x, starRingEnd ℂ (χ x) = χ x)
    (hψ : ∀ x, starRingEnd ℂ (ψ x) = ψ x) :
    ∑ x, signedTrace b χ x * signedTrace b ψ x =
      (b χ : ℝ) * b ψ * ((Nat.card G : ℝ) * if χ = ψ then 1 else 0) := by
  have h := Irr.cfInner_eq χ ψ
  rw [ClassFunction.cfInner_def, Fintype.card_eq_nat_card] at h
  have ha : ∑ x : G, χ x * ψ x = (Nat.card G : ℂ) * if χ = ψ then 1 else 0 := by
    rw [← h, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne' : (Nat.card G : ℂ) ≠ 0)]
    exact sum_congr rfl fun x _ => congrArg (fun z => χ x * z) (hψ x).symm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, signedTrace_cast hχ, signedTrace_cast hψ]
  rw [apply_ite Complex.ofReal]
  push_cast
  rw [← ha, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem signed_distance (hχ : ∀ x, starRingEnd ℂ (χ x) = χ x)
    (hψ : ∀ x, starRingEnd ℂ (ψ x) = ψ x)
    (hs : b χ ^ 2 = 1) (ht : b ψ ^ 2 = 1) (hne : χ ≠ ψ) :
    ∑ x, (signedTrace b χ x - signedTrace b ψ x) ^ 2 = 2 * (Nat.card G : ℝ) := by
  classical
  have he (x y : ℝ) : (x - y) ^ 2 = x * x - 2 * (x * y) + y * y := by ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, orthogonality b hχ hχ,
    orthogonality b hχ hψ, orthogonality b hψ hψ, ite_eq_left rfl,
    ite_eq_right hne, ite_eq_left rfl]
  have h₁ : (b χ : ℝ) * b χ = 1 := by rw [← sq]; exact_mod_cast hs
  have h₂ : (b ψ : ℝ) * b ψ = 1 := by rw [← sq]; exact_mod_cast ht
  rw [h₁, h₂]
  ring

theorem signed_nonneg (hc : ∀ x, column b x = 4 ∨ column b x = 0)
    (hc₁ : column b 1 = 0) (he : b Irr.one = 1) {m : ℕ} (hm : ¬ 2 ∣ m)
    (hm' : Nat.card G = 4 * m)
    (hχ : ∀ x, starRingEnd ℂ (χ x) = χ x) (hψ : ∀ x, starRingEnd ℂ (ψ x) = ψ x)
    (hs : b χ ^ 2 = 1) (ht : b ψ ^ 2 = 1) (hne : signedTrace b χ 1 ≠ signedTrace b ψ 1)
    (hi : ∀ x, x⁻¹ = x → realColumn b x ≠ 0 → ∃ i : ℤ, signedTrace b χ x - 1 = 2 * (i : ℝ)) :
    0 ≤ restrictedProduct (realColumn b) (signedTrace b χ) (signedTrace b ψ) := by
  have hB (x : G) : realColumn b x = 4 ∨ realColumn b x = 0 := by
    rcases hc x with h | h <;> simp [realColumn, h]
  obtain ⟨z, hz⟩ := signed_product hc hχ hψ hs ht he
  refine restricted_nonneg hB (by simp [realColumn, hc₁]) hne
    (signed_distance hχ hψ hs ht (by rintro rfl; contradiction)) hz ?_
  apply section_parity _ _ _ hB (signedTrace_integral hχ b) (signedTrace_integral hψ b)
    (realColumn_inv b) (signedTrace_inv b χ) (signedTrace_inv b ψ) hi hm
  rw [hm', Nat.cast_mul, Nat.cast_ofNat] at hz
  exact hz

end Erdos1160.Klein
