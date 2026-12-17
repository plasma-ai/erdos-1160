module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Erdos1160.PairedPrime

variable {p : ℕ} [Fact p.Prime]

local notation "R" => ZMod p

noncomputable def phase (t a : R) : ℂ := ZMod.stdAddChar (t * a)

noncomputable def difference (t a : R) : ℂ := 1 - phase t a

@[simp] theorem phase_zero_left (a : R) : phase 0 a = 1 := by simp [phase]
@[simp] theorem phase_zero_right (t : R) : phase t 0 = 1 := by simp [phase]
@[simp] theorem difference_zero (t : R) : difference t 0 = 0 := by simp [difference]

theorem phase_mul (s t a : R) : phase s a * phase t a = phase (s + t) a := by
  simp [phase, add_mul, AddChar.map_add_eq_mul]

theorem phase_neg_right (t a : R) : phase t (-a) = phase (-t) a := by
  simp [phase]

theorem sum_phase (t : R) : ∑ a, phase t a = if t = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

theorem add_self_ne_zero (hp : 2 < p) (t : R) (ht : t ≠ 0) : t + t ≠ 0 := by
  have htwo : (2 : R) ≠ 0 := by
    change ((2 : ℕ) : R) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  rw [← two_mul]
  exact mul_ne_zero htwo ht

theorem paired_root_orthogonality (hp : 2 < p) {t : R} (ht : t ≠ 0) :
    ∑ a, difference t a * (difference t a + difference t (-a)) = (p : ℂ) * 3 := by
  have hdouble := add_self_ne_zero hp t ht
  have h (a : R) :
      difference t a * (difference t a + difference t (-a)) =
        3 - 3 * phase t a - phase (-t) a + phase (t + t) a := by
    have hinv : phase t a * phase (-t) a = 1 := by rw [phase_mul]; simp
    rw [← phase_mul t t a]
    simp only [difference, phase_neg_right]
    linear_combination hinv
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum]
  norm_num [sum_phase, ht, hdouble, ZMod.card, nsmul_eq_mul]

theorem invert_expansion (T : R → ℂ) (m : R → ℕ)
    (hexp : ∀ a, T a = ∑ j, (m j : ℂ) * phase j a) (t : R) :
    ∑ a, phase (-t) a * T a = (p : ℂ) * (m t : ℂ) := by
  simp_rw [hexp, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ j, (m j : ℂ) * ∑ a, phase (j - t) a := by
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      rw [sub_eq_add_neg, ← phase_mul j (-t) a]
      ring
    _ = (p : ℂ) * (m t : ℂ) := by
      simp_rw [sum_phase, sub_eq_zero, mul_ite, mul_zero]
      simp [mul_comm]

theorem difference_coefficient (T : R → ℂ) (m : R → ℕ)
    (hexp : ∀ a, T a = ∑ j, (m j : ℂ) * phase j a) (t : R) :
    ∑ a, difference (-t) a * T a = (p : ℂ) * ((m 0 : ℂ) - m t) := by
  have hzero := invert_expansion T m hexp 0
  simp only [neg_zero, phase_zero_left, one_mul] at hzero
  simp only [difference, sub_mul, one_mul, sum_sub_distrib]
  rw [hzero, invert_expansion T m hexp t]
  ring

theorem multiplicity_neg (T : R → ℂ) (m : R → ℕ)
    (hexp : ∀ a, T a = ∑ j, (m j : ℂ) * phase j a)
    (heven : ∀ a, T (-a) = T a) (t : R) : m (-t) = m t := by
  have h := Equiv.sum_comp (Equiv.neg R) (fun a => phase (-t) a * T a)
  change (∑ a, phase (-t) (-a) * T (-a)) = ∑ a, phase (-t) a * T a at h
  simp only [phase_neg_right, neg_neg, heven] at h
  have hneg := invert_expansion T m hexp (-t)
  rw [neg_neg] at hneg
  rw [hneg, invert_expansion T m hexp t] at h
  have he : (m (-t) : ℂ) = m t := by
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne p)) h
  exact_mod_cast he

private theorem sum_square_transform {X : Type*} [Fintype X]
    (T : X → R → ℂ) (f : R → ℂ) :
    ∑ χ, (∑ a, f a * T χ a) ^ 2 =
      ∑ a, ∑ b, f a * f b * ∑ χ, T χ a * T χ b := by
  calc
    _ = ∑ χ, ∑ a, ∑ b, f a * f b * (T χ a * T χ b) := by
      simp only [pow_two, sum_mul, mul_sum]
      apply sum_congr rfl
      intro χ _
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring
    _ = ∑ a, ∑ b, f a * f b * ∑ χ, T χ a * T χ b := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      simp only [mul_sum]

theorem norm_of_paired_columns (hp : 2 < p) {X : Type*} [Fintype X] (T : X → R → ℂ)
    (hcol : ∀ a b : R, a ≠ 0 → b ≠ 0 →
      ∑ χ, T χ a * T χ b =
        (if b = a then (p : ℂ) else 0) + (if b = -a then (p : ℂ) else 0))
    {t : R} (ht : t ≠ 0) :
    ∑ χ, (∑ a, difference t a * T χ a) ^ 2 = (p : ℂ) ^ 2 * 3 := by
  classical
  let f := difference t
  have hf : f 0 = 0 := difference_zero _
  rw [sum_square_transform]
  change (∑ a, ∑ b, f a * f b * ∑ χ, T χ a * T χ b) = (p : ℂ) ^ 2 * 3
  have collapse (a : R) :
      ∑ b, f a * f b * (∑ χ, T χ a * T χ b) = (p : ℂ) * (f a * (f a + f (-a))) := by
    calc
      _ = ∑ b, ((if b = a then (p : ℂ) * (f a * f b) else 0) +
          (if b = -a then (p : ℂ) * (f a * f b) else 0)) := by
        apply sum_congr rfl
        intro b _
        by_cases ha : a = 0
        · simp [ha, hf]
        by_cases hb : b = 0
        · simp [hb, hf]
        rw [hcol a b ha hb]
        split_ifs <;> ring
      _ = _ := by rw [sum_add_distrib]; simp; ring
  simp_rw [collapse]
  rw [← mul_sum, paired_root_orthogonality hp ht]
  ring

theorem weight_of_identity_column {X : Type*} [Fintype X] (T : X → R → ℂ)
    (d : X → ℂ) (hcol : ∀ a : R, a ≠ 0 → ∑ χ, d χ * T χ a = 0) (t : R) :
    ∑ χ, d χ * ∑ a, difference t a * T χ a = 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  by_cases ha : a = 0
  · simp [ha]
  calc
    _ = difference t a * ∑ χ, d χ * T χ a := by
      rw [mul_sum]
      apply sum_congr rfl
      intro χ _
      ring
    _ = 0 := by rw [hcol a ha, mul_zero]

theorem integer_row_identities (hp : 2 < p) {X : Type*} [Fintype X] (T : X → R → ℂ)
    (m : X → R → ℕ) (d : X → ℕ)
    (hexp : ∀ χ a, T χ a = ∑ j, (m χ j : ℂ) * phase j a)
    (hcol : ∀ a b : R, a ≠ 0 → b ≠ 0 →
      ∑ χ, T χ a * T χ b =
        (if b = a then (p : ℂ) else 0) + (if b = -a then (p : ℂ) else 0))
    (hid : ∀ a : R, a ≠ 0 → ∑ χ, (d χ : ℂ) * T χ a = 0)
    {t : R} (ht : t ≠ 0) :
    (∑ χ, ((m χ 0 : ℤ) - m χ t) ^ 2 = 3) ∧
      (∑ χ, (d χ : ℤ) * ((m χ 0 : ℤ) - m χ t) = 0) := by
  have hv (χ : X) := difference_coefficient (T χ) (m χ) (hexp χ) t
  have hn := norm_of_paired_columns hp T hcol (neg_ne_zero.mpr ht)
  have hw := weight_of_identity_column T (fun χ => (d χ : ℂ)) hid (-t)
  simp_rw [hv, mul_pow] at hn
  rw [← mul_sum] at hn
  simp_rw [hv] at hw
  have hh (χ : X) : (d χ : ℂ) * ((p : ℂ) * ((m χ 0 : ℂ) - m χ t)) =
      (p : ℂ) * ((d χ : ℂ) * ((m χ 0 : ℂ) - m χ t)) := by ring
  simp_rw [hh] at hw
  rw [← mul_sum] at hw
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hn' : (∑ χ, ((m χ 0 : ℂ) - m χ t) ^ 2) = 3 := by
    exact mul_left_cancel₀ (pow_ne_zero 2 hp₀) hn
  have hw' : (∑ χ, (d χ : ℂ) * ((m χ 0 : ℂ) - m χ t)) = 0 := by
    exact (mul_eq_zero.mp hw).resolve_left hp₀
  exact ⟨by exact_mod_cast hn', by exact_mod_cast hw'⟩

end Erdos1160.PairedPrime
