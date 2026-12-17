module

public import Erdos1160.ComplementMoment
public import Erdos1160.KleinDistinct
import Erdos1160.PairedPrimeEdgeMoment

/-! # The linear and quadratic identities for the involution column -/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows Erdos1160.PairedPrime

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G] {P : Sylow 2 G} {t : G}
variable {K : Subgroup G} [Fintype K] {h : ℕ}

local instance kleinMomentsPrime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem Section.moments (S : Section P t K h)
    (hpairs : ∑ k : K, MonoidAlgebra.classMulCoeff G (ConjClasses.mk t)
      (ConjClasses.mk t) (ConjClasses.mk (t * k.val)) = 2 * h ^ 2)
    (b f : Irr G → ℤ) (hb : ∀ χ, (Nat.card K : ℂ)⁻¹ * ∑ k : K, χ (t * k.val) = (b χ : ℂ))
    (hf : ∀ χ, χ t = (f χ : ℂ)) :
    b Irr.one = 1 ∧ column b 1 = 0 ∧ (∑ χ, b χ ^ 2) = 4 ∧
      (∑ χ, signedDegree b χ) = 0 ∧ (∑ χ, b χ * f χ) = 4 ∧
      (∑ χ, momentWeight (Nat.card G) χ.degreeNat (f χ) * b χ) =
        32 * (Nat.card K : ℤ) * h ^ 2 := by
  classical
  have hne : (Nat.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h₁ : column b 1 = 0 := by
    have h' := average_column_degree K S.odd t S.order S.comm (a := 1) one_ne_zero
    simp only [averageColumn, ZMod.val_one, pow_one, hb] at h'
    simp only [column, Irr.degreeNat_spec, h']
  have hcol (k : K) : ∑ χ, χ (t * k.val) * (b χ : ℂ) = 4 := by
    rw [S.indicator b hb, ite_eq_left (show ∃ z : K, IsConj (t * k.val) (t * z.val)
      from ⟨k, IsConj.refl _⟩)]
  refine ⟨?_, h₁, ?_, ?_, ?_, ?_⟩
  · have he := (hb Irr.one).symm
    simp only [Irr.one_apply, sum_const, card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card, inv_mul_cancel₀ hne] at he
    exact_mod_cast he
  · have he : ∑ χ, (b χ : ℂ) ^ 2 = 4 := by
      have he' (χ : Irr G) : (b χ : ℂ) ^ 2 =
          (Nat.card K : ℂ)⁻¹ * ∑ k : K, χ (t * k.val) * (b χ : ℂ) := by
        rw [← sum_mul, ← mul_assoc, hb, sq]
      simp_rw [he', ← mul_sum]
      rw [sum_comm]
      simp only [hcol, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        inv_mul_cancel_left₀ hne]
    exact_mod_cast he
  · simp only [column, Irr.degreeNat_spec, mul_comm _ (b _ : ℂ)] at h₁
    unfold signedDegree
    exact_mod_cast h₁
  · have he := hcol 1
    simp only [Subgroup.coe_one, mul_one, hf, mul_comm (f _ : ℂ)] at he
    exact_mod_cast he
  ·
    have hw (χ : Irr G) : (Nat.card G : ℂ) * (χ t ^ 2 / χ 1) =
        (momentWeight (Nat.card G) χ.degreeNat (f χ) : ℂ) := by
      obtain ⟨d, hd, hdvd⟩ := Irr.exists_degree_dvd_card χ
      have hed : χ.degreeNat = d := by exact_mod_cast χ.degreeNat_spec.symm.trans hd
      have hdiv' : (↑(Nat.card G / χ.degreeNat) : ℂ) * χ.degreeNat = Nat.card G := by
        exact_mod_cast Nat.div_mul_cancel (hed ▸ hdvd : χ.degreeNat ∣ Nat.card G)
      have hne : (χ.degreeNat : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr χ.degreeNat_pos.ne'
      rw [hf, Irr.degreeNat_spec, momentWeight]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      field_simp
      linear_combination (f χ : ℂ) ^ 2 * hdiv'.symm
    let count (k : K) := MonoidAlgebra.classMulCoeff G (ConjClasses.mk t) (ConjClasses.mk t)
      (ConjClasses.mk (t * k.val))
    let C := Nat.card (centralizer ({t} : Set G))
    have hq (k : K) :
        (∑ χ, (momentWeight (Nat.card G) χ.degreeNat (f χ) : ℂ) * χ (t * k.val)) =
          (count k : ℂ) * C ^ 2 := by
      have h := class_square_complex_moment t (t * k.val)
      simpa only [hw, map_sum, map_mul, map_intCast, starRingEnd_self_apply, map_pow,
        map_natCast, count, C] using congrArg (starRingEnd ℂ) h
    have he : ∑ χ, (momentWeight (Nat.card G) χ.degreeNat (f χ) : ℂ) * (b χ : ℂ) =
        32 * (Nat.card K : ℂ) * h ^ 2 := by
      simp_rw [← hb, mul_left_comm _ (Nat.card K : ℂ)⁻¹, ← mul_sum]
      simp_rw [mul_sum]
      rw [sum_comm]
      simp only [← mul_sum, hq, ← sum_mul, ← Nat.cast_sum]
      unfold count C
      rw [hpairs, S.centralizer_card]
      push_cast
      field_simp
      ring
    exact_mod_cast he

end Erdos1160.Klein
