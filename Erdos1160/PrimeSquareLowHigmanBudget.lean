module

public import Erdos1160.Hypotheses
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1160

/-- The triangular presentation count supplies the binary kernel bound
when its exponent is at most eighteen twenty-fifths of the full cutoff. -/
theorem higmanExponent_prime_square_low {m r s u : ℕ} (hm : m = r + s)
    (hm515 : 515 ≤ m) (hr : 25 * r ≤ 18 * m) (hu2 : 2 * u ≤ s + 1) :
    ((r + 1).choose 3 : ℝ) +
      (↑(min 3 u * r.choose 2 + r * (u + 1).choose 2 + 4 * r + 3 * s + 4) : ℝ) +
      3 * (m : ℝ) ≤ higmanExponent m := by
  let x : ℝ := r
  let y : ℝ := s
  let z : ℝ := u
  let t : ℝ := m
  let v := 18 * t / 25
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht515 : 515 ≤ t := by dsimp [t]; exact_mod_cast hm515
  have hsum : t = x + y := by dsimp [t, x, y]; exact_mod_cast hm
  have hxt : x ≤ t := by linarith only [hsum, hy]
  have hyt : y ≤ t := by linarith only [hsum, hx]
  have hxv : x ≤ v := by
    have h := (show 25 * x ≤ 18 * t by dsimp [x, t]; exact_mod_cast hr)
    dsimp [v]
    linarith only [h]
  have hzv : z ≤ (y + 1) / 2 := by
    have h := (show 2 * z ≤ y + 1 by dsimp [z, y]; exact_mod_cast hu2)
    linarith only [h]
  have hpoly : 0 ≤ 7 * (v ^ 2 + v * x + x ^ 2) - 6 * t * (v + x) + 3 * t ^ 2 := by
    rw [show 7 * (v ^ 2 + v * x + x ^ 2) - 6 * t * (v + x) + 3 * t ^ 2 =
      21 / 4 * (v + x - 4 * t / 7) ^ 2 + 7 / 4 * (v - x) ^ 2 + 9 / 7 * t ^ 2 by ring]
    positivity
  have hdiff := mul_nonneg (sub_nonneg.mpr hxv) hpoly
  have hcubic : x ^ 3 / 6 + x * y ^ 2 / 8 ≤ 7 / 100 * t ^ 3 := by
    rw [show y = t - x by linarith only [hsum]]
    dsimp only [v] at hdiff
    nlinarith only [hdiff, pow_nonneg ht 3]
  have hx2 : x ^ 2 ≤ (18 * t / 25) ^ 2 := pow_le_pow_left₀ hx hxv 2
  have hxy : x * y ≤ t ^ 2 / 4 := by
    rw [hsum]
    nlinarith only [sq_nonneg (x - y)]
  have hcode : ((r + 1).choose 3 : ℝ) ≤ (x + 1) ^ 3 / 6 := by
    simpa [x, Nat.factorial] using (Nat.choose_le_pow_div (α := ℝ) 3 (r + 1))
  have hd : (min 3 u : ℝ) ≤ 3 := by exact_mod_cast (min_le_left (3 : ℕ) u)
  have hr2 : (r.choose 2 : ℝ) ≤ x ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    change (x * (x - 1) / 2) ≤ _
    nlinarith only [hx]
  have hA : (min 3 u : ℝ) * (r.choose 2 : ℝ) ≤ 3 * (x ^ 2 / 2) :=
    mul_le_mul hd hr2 (by positivity) (by norm_num)
  have hz2 : z ^ 2 ≤ ((y + 1) / 2) ^ 2 := pow_le_pow_left₀ hz hzv 2
  have hB : x * ((u + 1).choose 2 : ℝ) ≤
      x * (y ^ 2 / 8 + y / 2 + 3 / 8) := by
    apply mul_le_mul_of_nonneg_left _ hx
    rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
    change (z + 1) * (z + 1 - 1) / 2 ≤ _
    nlinarith only [hz2, hzv]
  calc
    _ ≤ 7 / 100 * t ^ 3 + 5 / 4 * t ^ 2 + 11 * t + 5 := by
      push_cast
      change ((r + 1).choose 3 : ℝ) + ((min 3 u : ℝ) * (r.choose 2 : ℝ) +
        x * ((u + 1).choose 2 : ℝ) + 4 * x + 3 * y + 4) + 3 * t ≤ _
      nlinarith only [hcode, hA, hB, hcubic, hx2, hxy, hxt, hyt, ht]
    _ ≤ _ := by
      change 7 / 100 * t ^ 3 + 5 / 4 * t ^ 2 + 11 * t + 5 ≤
        2 / 27 * t ^ 3 - 4 / 9 * t ^ 2 + 2 / 9 * t - 2
      have hshift : 0 ≤ t - 515 := sub_nonneg.mpr ht515
      nlinarith only [hshift, sq_nonneg (t - 515),
        mul_nonneg hshift (sq_nonneg (t - 515))]

end Erdos1160

/-- info: 'Erdos1160.higmanExponent_prime_square_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.higmanExponent_prime_square_low
