module

public import Erdos1160.PairedPrimeFourier
import all Erdos1160.PairedPrimeFourier

import Mathlib.Tactic

/-!
# Multiplicity differences for prime-order character orbits

The squared norm of the difference of two restriction multiplicity columns
is determined by the multipliers fusing powers of a cyclic subgroup.
-/

@[expose] public section

open Finset

namespace Erdos1160.PrimeOrbit

open PairedPrime

variable {p : ℕ} [Fact p.Prime]

local notation "R" => ZMod p

def orbitTerm (v w r : R) : ℤ :=
  (if r * v = v then 1 else 0) - (if r * w = v then 1 else 0) -
    (if r * v = w then 1 else 0) + (if r * w = w then 1 else 0)

private noncomputable def gap (v w a : R) : ℂ := phase (-v) a - phase (-w) a

private theorem gap_pair_sum (v w r : R) :
    ∑ a : R, gap v w a * gap v w (-(r * a)) = (p : ℂ) * (orbitTerm v w r : ℤ) := by
  have he (u a : R) : phase (-u) (-(r*a)) = phase (r*u) a := by
    unfold phase
    congr 1
    ring
  have h (a : R) : gap v w a * gap v w (-(r*a)) =
      phase (r*v-v) a - phase (r*w-v) a - phase (r*v-w) a + phase (r*w-w) a := by
    simp only [gap, he, sub_eq_add_neg, ← phase_mul]
    ring
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib]
  simp only [sum_phase, sub_eq_zero, orbitTerm, Int.cast_add, Int.cast_sub, Int.cast_ite,
    Int.cast_one, Int.cast_zero]
  split_ifs <;> ring

/-- A Fourier transform of the nonzero character columns gives the integer
inner products without requiring these character values to be real. -/
theorem norm_sub_multiplicities {X I : Type*} [Fintype X] [Fintype I]
    (T : X → R → ℂ) (m : X → R → ℕ) (r : I → R)
    (hexp : ∀ χ a, T χ a = ∑ j, (m χ j : ℂ) * phase j a)
    (hcol : ∀ a b : R, a ≠ 0 → b ≠ 0 → ∑ χ, T χ a * T χ b =
      ∑ i, if b = -(r i * a) then (p : ℂ) else 0)
    (v w : R) :
    ∑ χ, ((m χ v : ℤ) - m χ w) ^ 2 = ∑ i, orbitTerm v w (r i) := by
  classical
  let f := gap v w
  have hf : f 0 = 0 := by simp [f, gap]
  have htransform (χ) : ∑ a, f a * T χ a = (p : ℂ) * ((m χ v : ℂ) - m χ w) := by
    simp only [f, gap, sub_mul, sum_sub_distrib]
    rw [invert_expansion _ _ (hexp χ), invert_expansion _ _ (hexp χ)]
    ring
  have hcollapse (a : R) :
      ∑ b : R, f a * f b * ∑ χ, T χ a * T χ b =
        (p : ℂ) * ∑ i, f a * f (-(r i * a)) := by
    calc
      _ = ∑ b : R, ∑ i, if b = -(r i * a) then (p : ℂ) * (f a * f b) else 0 := by
        apply sum_congr rfl
        intro b _
        by_cases ha : a = 0
        · simp [ha, hf]
        by_cases hb : b = 0
        · simp [hb, hf]
        rw [hcol a b ha hb, mul_sum]
        apply sum_congr rfl
        intro i _
        split_ifs <;> ring
      _ = _ := by rw [sum_comm, mul_sum]; simp
  have h := sum_square_transform T f
  simp_rw [htransform, mul_pow, hcollapse] at h
  rw [← mul_sum, ← mul_sum, sum_comm] at h
  change (p : ℂ) ^ 2 * ∑ χ, ((m χ v : ℂ) - m χ w) ^ 2 =
      (p : ℂ) * ∑ i, ∑ a, gap v w a * gap v w (-(r i * a)) at h
  simp_rw [gap_pair_sum] at h
  rw [← mul_sum, ← mul_assoc, ← pow_two] at h
  have he := mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne p) : (p : ℂ) ≠ 0)) h
  exact_mod_cast he

end Erdos1160.PrimeOrbit
