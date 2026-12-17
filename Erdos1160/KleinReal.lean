module

public import Erdos1160.KleinPositivity
import Mathlib.Tactic.NormNum

/-! # Signed real characters on the involution section -/

@[expose] public section

open Finset

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G]

noncomputable def realColumn (b : Irr G → ℤ) (x : G) : ℝ := (column b x).re

noncomputable def signedTrace (b : Irr G → ℤ) (χ : Irr G) (x : G) : ℝ :=
  b χ * (χ x).re

theorem irr_inv (χ : Irr G) (x : G) : χ x⁻¹ = starRingEnd ℂ (χ x) := by
  obtain ⟨N, _, hN⟩ := χ.exists_simple'
  change χ.toClassFunction x⁻¹ = starRingEnd ℂ (χ.toClassFunction x)
  rw [hN, MonoidAlgebra.moduleCharacter_eq_ofModule'_character,
    MonoidAlgebra.moduleCharacter_eq_ofModule'_character, Representation.char_inv]

theorem realColumn_inv (b : Irr G → ℤ) (x : G) : realColumn b x⁻¹ = realColumn b x := by
  have h : column b x⁻¹ = starRingEnd ℂ (column b x) := by simp [column, irr_inv]
  simp [realColumn, h]

theorem signedTrace_inv (b : Irr G → ℤ) (χ : Irr G) (x : G) :
    signedTrace b χ x⁻¹ = signedTrace b χ x := by simp [signedTrace, irr_inv]

theorem signedTrace_one (b : Irr G → ℤ) (χ : Irr G) :
    signedTrace b χ 1 = b χ * (χ.degreeNat : ℝ) := by simp [signedTrace, Irr.degreeNat_spec]

theorem real_of_unique {K : Subgroup G} [Fintype K] {t : G} {b : Irr G → ℤ}
    (hb : ∀ χ, (Nat.card K : ℂ)⁻¹ * ∑ k : K, χ (t * k.val) = (b χ : ℂ))
    {χ : Irr G} (hu : ∀ ψ : Irr G, b ψ = b χ → ψ.degreeNat = χ.degreeNat → ψ = χ)
    (x : G) : starRingEnd ℂ (χ x) = χ x := by
  obtain ⟨ψ, hψ⟩ := conjugate_character χ
  have he : b ψ = b χ := by
    have h := congrArg (starRingEnd ℂ) (hb χ)
    simp only [map_mul, map_inv₀, map_natCast, map_sum, map_intCast, ← hψ] at h
    exact_mod_cast (hb ψ).symm.trans h
  have hd : ψ.degreeNat = χ.degreeNat := by
    have h := hψ 1
    rw [Irr.degreeNat_spec, Irr.degreeNat_spec, map_natCast] at h
    exact_mod_cast h
  exact (hψ x).symm.trans (congrArg (fun η : Irr G => η x) (hu ψ he hd))

variable {b : Irr G → ℤ} {χ ψ : Irr G}

theorem signedTrace_cast (hχ : ∀ x, starRingEnd ℂ (χ x) = χ x) (b : Irr G → ℤ) (x : G) :
    (signedTrace b χ x : ℂ) = b χ * χ x := by
  rw [signedTrace, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.conj_eq_iff_re.mp (hχ x)]

theorem signedTrace_integral (hχ : ∀ x, starRingEnd ℂ (χ x) = χ x) (b : Irr G → ℤ) (x : G) :
    IsIntegral ℤ (signedTrace b χ x : ℂ) := by
  rw [signedTrace_cast hχ]
  have hi : IsIntegral ℤ (b χ : ℂ) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := b χ))
  exact hi.mul (χ.isIntegral_apply x)

theorem realColumn_cast (hc : ∀ x, column b x = 4 ∨ column b x = 0) (x : G) :
    (realColumn b x : ℂ) = starRingEnd ℂ (column b x) := by
  unfold realColumn
  rcases hc x with h | h <;> rw [h] <;> norm_num [map_ofNat]

theorem signedTrace_sum (hc : ∀ x, column b x = 4 ∨ column b x = 0)
    (hχ : ∀ x, starRingEnd ℂ (χ x) = χ x) (hs : b χ ^ 2 = 1) :
    ∑ x, realColumn b x * signedTrace b χ x = (Nat.card G : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [Complex.ofReal_mul, realColumn_cast hc, signedTrace_cast hχ]
  have h : (b χ : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  simp_rw [mul_comm (starRingEnd ℂ _), mul_assoc]
  rw [← mul_sum, column_sum, mul_left_comm, ← sq, h, mul_one]

end Erdos1160.Klein
