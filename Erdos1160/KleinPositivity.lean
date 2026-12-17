module

public import Erdos1160.KleinParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Positivity of the inner products for distinct degrees -/

@[expose] public section

open Finset

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G]

noncomputable def restrictedProduct (B X Y : G → ℝ) : ℝ :=
  ∑ x, B x * ((X x - 1) * (Y x - 1))

theorem restricted_nonneg {B X Y : G → ℝ} (hB : ∀ x, B x = 4 ∨ B x = 0)
    (hB₁ : B 1 = 0) (hne : X 1 ≠ Y 1)
    (hn : ∑ x, (X x - Y x) ^ 2 = 2 * (Nat.card G : ℝ))
    {z : ℤ} (hz : restrictedProduct B X Y = (Nat.card G : ℝ) * z) (he : 2 ∣ z) :
    0 ≤ restrictedProduct B X Y := by
  have hlt : -4 * restrictedProduct B X Y < 4 * ∑ x, (X x - Y x) ^ 2 := by
    unfold restrictedProduct
    rw [mul_sum, mul_sum]
    apply sum_lt_sum
    · intro x _
      rcases hB x with h | h <;> rw [h]
      · nlinarith [sq_nonneg (X x + Y x - 2)]
      · nlinarith [sq_nonneg (X x - Y x)]
    · refine ⟨1, mem_univ _, ?_⟩
      rw [hB₁, zero_mul, mul_zero]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  rw [hn, hz] at hlt
  have hpos : 0 < (Nat.card G : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hz' : (-2 : ℝ) < z := by
    apply lt_of_mul_lt_mul_left _ hpos.le
    linarith
  have hz'' : (-2 : ℤ) < z := by exact_mod_cast hz'
  rw [hz]
  exact mul_nonneg hpos.le (by exact_mod_cast (show 0 ≤ z by omega))

omit [Group G] in
theorem restricted_eq_one {B X Y Z : G → ℝ} (hB : ∀ x, B x = 4 ∨ B x = 0)
    (h : ∀ x, B x = 4 → X x + Y x + Z x = 3)
    (hy : 0 ≤ restrictedProduct B X Y) (hz : 0 ≤ restrictedProduct B X Z)
    {t : G} (ht : B t = 4) : X t = 1 := by
  have he : restrictedProduct B X X + restrictedProduct B X Y + restrictedProduct B X Z = 0 := by
    unfold restrictedProduct
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_eq_zero
    intro x _
    rcases hB x with hb | hb
    · linear_combination B x * (X x - 1) * h x hb
    · rw [hb]
      ring
  have hs : B t * ((X t - 1) * (X t - 1)) ≤ restrictedProduct B X X := by
    apply single_le_sum _ (mem_univ t)
    intro x _
    apply mul_nonneg _ (mul_self_nonneg _)
    rcases hB x with hb | hb <;> norm_num [hb]
  rw [ht] at hs
  nlinarith

end Erdos1160.Klein
