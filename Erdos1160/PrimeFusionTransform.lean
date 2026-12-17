module

public import Erdos1160.PairedPrimeTraceRestriction

/-!
# Fourier coefficients of the columns on a cyclic Sylow subgroup

The conjugacy classes on the nonidentity elements are the orbits of a
set of multipliers. Taking differences of Fourier coefficients makes
the identity column drop out of the inner-product calculation.
-/

@[expose] public section

open Finset Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime]

local notation "R" => ZMod p

private theorem sum_difference_pair {i j v : R} (hi : i ≠ 0) (hj : j ≠ 0) (hv : v ≠ 0) :
    ∑ a, difference (-i) (v * a) * starRingEnd ℂ (difference (-j) a) =
      (p : ℂ) + if i * v = j then (p : ℂ) else 0 := by
  have he (a : R) :
      difference (-i) (v * a) * starRingEnd ℂ (difference (-j) a) =
        1 - phase (-(i * v)) a - phase j a + phase (j - i * v) a := by
    have h : phase (-i) (v * a) = phase (-(i * v)) a := by
      simp [phase, mul_assoc]
    rw [difference, difference, map_sub, map_one, star_phase, phase_neg_right, neg_neg,
      h, sub_eq_add_neg j, ← phase_mul]
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
  simp [sum_phase, hj, hi, hv, ZMod.card, sub_eq_zero, eq_comm]

variable {α : Type*} [Fintype α]

private theorem difference_inner_column (U : Finset R) (T : α → R → ℂ)
    (B : α → ℤ) (i : R) (hB : ∀ x, ∑ a, difference (-i) a * T x a = (p : ℂ) * B x)
    (b : R)
    (hcol : ∀ a, a ≠ 0 → ∑ x, T x a * starRingEnd ℂ (T x b) =
      ∑ v ∈ U, if a = v * b then (p : ℂ) else 0) :
    ∑ x, (B x : ℂ) * starRingEnd ℂ (T x b) = ∑ v ∈ U, difference (-i) (v * b) := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  apply mul_left_cancel₀ hp
  calc
    _ = ∑ x, ∑ a, difference (-i) a * (T x a * starRingEnd ℂ (T x b)) := by
      simp_rw [mul_sum, ← mul_assoc, ← hB, sum_mul]
    _ = ∑ a, ∑ v ∈ U, difference (-i) a * (if a = v * b then (p : ℂ) else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      by_cases ha : a = 0
      · simp [ha]
      rw [← mul_sum, hcol a ha, mul_sum]
    _ = _ := by
      rw [sum_comm]
      simp [mul_sum, mul_comm]

/-- Taking Fourier differences gives an integral Gram matrix. -/
theorem fusion_difference_dot (U : Finset R) (hU : (0 : R) ∉ U)
    (T : α → R → ℂ) (m : α → R → ℕ)
    (hexp : ∀ x a, T x a = ∑ j, (m x j : ℂ) * phase j a)
    (hcol : ∀ a b, a ≠ 0 → b ≠ 0 → ∑ x, T x a * starRingEnd ℂ (T x b) =
      ∑ v ∈ U, if a = v * b then (p : ℂ) else 0)
    {i j : R} (hi : i ≠ 0) (hj : j ≠ 0) :
    ∑ x, ((m x 0 : ℤ) - m x i) * ((m x 0 : ℤ) - m x j) =
      (U.card : ℤ) + if j ∈ U.image (i * ·) then 1 else 0 := by
  classical
  let B (i : R) (x : α) := (m x 0 : ℤ) - m x i
  have hB (i : R) (x : α) :
      ∑ a, difference (-i) a * T x a = (p : ℂ) * B i x := by
    simpa only [B, Int.cast_sub, Int.cast_natCast] using
      difference_coefficient (T x) (m x) (hexp x) i
  have hstar (x : α) : (p : ℂ) * B j x =
      ∑ a, starRingEnd ℂ (difference (-j) a) * starRingEnd ℂ (T x a) := by
    simpa only [map_sum, map_mul, map_natCast, map_intCast] using
      (congrArg (starRingEnd ℂ) (hB j x)).symm
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have h : ∑ x, (B i x : ℂ) * B j x =
      (U.card : ℂ) + if j ∈ U.image (i * ·) then 1 else 0 := by
    apply mul_right_cancel₀ hp
    calc
      _ = ∑ b, starRingEnd ℂ (difference (-j) b) *
          ∑ x, (B i x : ℂ) * starRingEnd ℂ (T x b) := by
        rw [sum_mul]
        simp_rw [mul_assoc, mul_comm _ (p : ℂ), hstar, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro x _
        ring
      _ = ∑ b, ∑ v ∈ U, difference (-i) (v * b) * starRingEnd ℂ (difference (-j) b) := by
        apply sum_congr rfl
        intro b _
        by_cases hb : b = 0
        · simp [hb]
        rw [difference_inner_column U T _ i (hB i) b (fun a ha => hcol a b ha hb),
          mul_comm, sum_mul]
      _ = ∑ v ∈ U, ((p : ℂ) + if i * v = j then (p : ℂ) else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun v hv =>
          sum_difference_pair hi hj (fun h => hU (h ▸ hv))
      _ = _ := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, add_mul]
        congr 1
        have hinj : Set.InjOn (i * ·) (U : Set R) :=
          fun _ _ _ _ he => mul_left_cancel₀ hi he
        rw [← sum_image hinj (f := fun x => if x = j then (p : ℂ) else 0)]
        simp [ite_mul]
  change ∑ x, B i x * B j x = _
  exact_mod_cast h

end Erdos1160.CharacterRows
