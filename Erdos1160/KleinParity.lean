module

public import Erdos1160.KleinCharacters
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Even inner products on an involution section

An inverse-invariant sum of algebraic integers is even if each
self-inverse term is even. The section has odd size, so its integral
averages inherit this parity.
-/

@[expose] public section

open Finset Erdos1160.CharacterRows

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G]

theorem even_average (F : G → ℂ) (hi : ∀ x, IsIntegral ℤ (F x))
    (hinv : ∀ x, F x⁻¹ = F x) (hs : ∀ x, x⁻¹ = x → IsIntegral ℤ (F x / 2))
    {m : ℕ} (hm : ¬ 2 ∣ m) {z : ℤ} (hz : ∑ x, F x = (m : ℂ) * z) :
    (2 : ℤ) ∣ z := by
  classical
  let : LinearOrder G := LinearOrder.lift' (Fintype.equivFin G) (Fintype.equivFin G).injective
  let f (x : G) := if x < x⁻¹ then F x else if x⁻¹ = x then F x / 2 else 0
  have hf (x : G) : IsIntegral ℤ (f x) := by
    unfold f
    split
    · exact hi x
    split
    · exact hs x (by assumption)
    · exact isIntegral_zero
  have he (x : G) : F x = f x + f x⁻¹ := by
    unfold f
    rw [hinv, inv_inv]
    rcases lt_trichotomy x x⁻¹ with h | h | h
    · simp [h, h.not_gt, h.ne]
    · rw [← h]
      simp
    · simp [h, h.not_gt, h.ne]
  have hd : (2 : ℤ) ∣ (m : ℤ) * z := by
    have hI : IsIntegral ℤ (∑ x, f x) := IsIntegral.sum _ fun x _ => hf x
    refine int_dvd_of_integral_mul (v := 2) (by decide) hI ?_
    rw [Int.cast_mul, Int.cast_natCast, ← hz]
    conv_lhs => arg 2; ext x; rw [he x]
    have hf' : ∑ x, f x⁻¹ = ∑ x, f x := Equiv.sum_comp (Equiv.inv G) f
    rw [sum_add_distrib, hf']
    push_cast
    ring
  have hodd : ¬ (2 : ℤ) ∣ (m : ℤ) := by exact_mod_cast hm
  exact (Int.prime_two.dvd_mul.mp hd).resolve_left hodd

theorem section_parity (B X Y : G → ℝ) (hB : ∀ x, B x = 4 ∨ B x = 0)
    (hi : ∀ x, IsIntegral ℤ (X x : ℂ)) (hj : ∀ x, IsIntegral ℤ (Y x : ℂ))
    (hinv : ∀ x, B x⁻¹ = B x) (hx : ∀ x, X x⁻¹ = X x) (hy : ∀ x, Y x⁻¹ = Y x)
    (hs : ∀ x, x⁻¹ = x → B x ≠ 0 → ∃ i : ℤ, X x - 1 = 2 * (i : ℝ))
    {m : ℕ} (hm : ¬ 2 ∣ m) {z : ℤ}
    (hz : ∑ x, B x * ((X x - 1) * (Y x - 1)) = 4 * (m : ℝ) * z) :
    (2 : ℤ) ∣ z := by
  let F (x : G) := ((B x : ℂ) / 4) * (((X x : ℂ) - 1) * ((Y x : ℂ) - 1))
  apply even_average F _ _ _ hm
  · have h : (∑ x, F x) * 4 = (m : ℂ) * z * 4 := by
      rw [sum_mul]
      have he := congrArg Complex.ofReal hz
      push_cast at he
      rw [mul_right_comm, mul_comm _ (4 : ℂ), ← he]
      exact sum_congr rfl fun x _ => by unfold F; ring
    exact mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) h
  · intro x
    unfold F
    rcases hB x with h | h
    · rw [h, Complex.ofReal_ofNat, div_self (by norm_num : (4 : ℂ) ≠ 0), one_mul]
      exact ((hi x).sub isIntegral_one).mul ((hj x).sub isIntegral_one)
    · rw [h, Complex.ofReal_zero, zero_div, zero_mul]
      exact isIntegral_zero
  · intro x
    simp only [F, hinv, hx, hy]
  · intro x he
    unfold F
    rcases hB x with h | h
    · obtain ⟨i, hi⟩ := hs x he (by rw [h]; norm_num)
      have hi' := congrArg Complex.ofReal hi
      push_cast at hi'
      rw [h, Complex.ofReal_ofNat, div_self (by norm_num : (4 : ℂ) ≠ 0), one_mul, hi',
        mul_assoc, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
      have hI : IsIntegral ℤ (i : ℂ) := by
        simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := i))
      exact hI.mul ((hj x).sub isIntegral_one)
    · simp only [h, Complex.ofReal_zero, zero_div, zero_mul]
      exact isIntegral_zero

end Erdos1160.Klein
