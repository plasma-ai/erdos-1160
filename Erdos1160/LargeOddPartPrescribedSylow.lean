module

public import Erdos1160.AllGroupPrescribedSylow

import all Erdos1160.NonsolvablePrescribedSylow
import Erdos1160.HigmanSimsFinite8192Endpoint

/-! # An explicit large odd-part cutoff from the prescribed Sylow bound -/

public section

set_option autoImplicit false

open Finset

namespace Erdos1160

private theorem dyadic_le_triangular_cubic (a : ℕ) :
    (g (2 ^ a) : ℝ) ≤ (2 : ℝ) ^ ((a : ℝ) ^ 3 / 6) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  calc
    _ ≤ (2 : ℝ) ^ (a + 1).choose 3 := by exact_mod_cast PrimePresentation.g_prime_pow_le
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (choose_three_le_cube_div a)

private theorem dyadic_le_sims_cubic {a : ℕ} (ha : 25017 ≤ a) :
    (g (2 ^ a) : ℝ) ≤ (2 : ℝ) ^ (2 / 27 * (a : ℝ) ^ 3 + 4) := by
  have hexp : higmanExponent (a + 1) - a ≤ 2 / 27 * (a : ℝ) ^ 3 := by
    unfold higmanExponent
    push_cast
    nlinarith only [Nat.cast_nonneg (α := ℝ) a, sq_nonneg (a : ℝ)]
  calc
    _ ≤ (9 : ℝ) * (2 : ℝ) ^ (higmanExponent (a + 1) - a) :=
      powerUpperBound_finite_6144_endpoint a (by omega)
    _ ≤ (2 : ℝ) ^ (2 / 27 * (a : ℝ) ^ 3) * (2 : ℝ) ^ (4 : ℝ) := by
      rw [mul_comm (9 : ℝ)]
      refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) ?_ (by norm_num)
        (by positivity)
      rw [show (4 : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    _ = _ := (Real.rpow_add (by norm_num) _ _).symm

/-- On the range up to three quarters of the comparison exponent, the
triangular binary bound and the odd cubic are below their endpoint chord. -/
private theorem triangular_mixed_cubic_le {a b m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ m) (hsmall : 4 * a ≤ 3 * m) :
    a ^ 3 / 6 + b ^ 3 / 15 ≤ 13 / 180 * m ^ 3 := by
  have hm : 0 ≤ m := by linarith only [ha, hb, hab]
  have hbpow := pow_le_pow_left₀ hb (show b ≤ m - a by linarith only [hab]) 3
  have hchord := mul_nonneg (mul_nonneg ha (show 0 ≤ 3 * m / 4 - a by linarith only [hsmall]))
    (show 0 ≤ (a + 3 * m / 4) / 10 + m / 5 by positivity)
  have hlinear := mul_le_mul_of_nonneg_right hsmall (sq_nonneg m)
  have hcube : 0 ≤ m ^ 3 := pow_nonneg hm _
  nlinarith only [hbpow, hchord, hlinear, hcube]

/-- When the binary exponent is large, the loss in its cubic term is linear
in the odd logarithm, with coefficient sufficient at ninety bits. -/
private theorem sims_mixed_cubic_le {a b m : ℝ}
    (ha : 0 ≤ a) (hab : a + b ≤ m) (hlarge : 3 * m ≤ 4 * a) (hb : 90 ≤ b) :
    2 / 27 * a ^ 3 + b ^ 3 / 15 + 15 * m ^ 2 ≤ 2 / 27 * m ^ 3 := by
  have hm : 0 ≤ m := by linarith only [ha, hb, hab]
  have hb₀ : 0 ≤ b := by linarith only [hb]
  have hma : 3 * m / 4 ≤ a := by linarith only [hlarge]
  have hma₂ := pow_le_pow_left₀ (show 0 ≤ 3 * m / 4 by positivity) hma 2
  have hcross := mul_le_mul_of_nonneg_right hma hm
  have hquad : 37 / 16 * m ^ 2 ≤ m ^ 2 + m * a + a ^ 2 :=
    by nlinarith only [hma₂, hcross]
  have hgap : 37 / 16 * b * m ^ 2 ≤ m ^ 3 - a ^ 3 := by
    have hfirst := mul_le_mul_of_nonneg_left hquad hb₀
    have hsecond := mul_le_mul_of_nonneg_right (show b ≤ m - a by linarith only [hab])
      (show 0 ≤ m ^ 2 + m * a + a ^ 2 by positivity)
    nlinarith only [hfirst, hsecond]
  have hbpow := pow_le_pow_left₀ hb₀ (show b ≤ m / 4 by linarith only [hab, hlarge]) 2
  have hbcube := mul_le_mul_of_nonneg_left hbpow hb₀
  have hcost := mul_le_mul_of_nonneg_right hb (sq_nonneg m)
  nlinarith only [hgap, hbcube, hcost, sq_nonneg m]

/-- The dyadic checkpoint may replace a smaller binary exponent when the
odd logarithm is at most a quarter of the comparison exponent. -/
private theorem sims_checkpoint_cubic_le {b m : ℝ}
    (hb : 0 ≤ b) (hquarter : b ≤ m / 4) (hm : 25205 ≤ m) :
    2 / 27 * (25017 : ℝ) ^ 3 + b ^ 3 / 15 + 15 * m ^ 2 ≤ 2 / 27 * m ^ 3 := by
  let c : ℝ := 25017 / 25205
  have hcm : 25017 ≤ c * m := by dsimp only [c]; linarith only [hm]
  have hcpow := pow_le_pow_left₀ (by norm_num) hcm 3
  have hbpow := pow_le_pow_left₀ hb hquarter 3
  have hmargin : 15 ≤ (2 / 27 - (2 / 27 * c ^ 3 + 1 / 960)) * m := by
    have hc : 0 ≤ 2 / 27 - (2 / 27 * c ^ 3 + 1 / 960) := by norm_num [c]
    exact (by norm_num [c] : (15 : ℝ) ≤ (2 / 27 - (2 / 27 * c ^ 3 + 1 / 960)) * 25205).trans
      (mul_le_mul_of_nonneg_left hm hc)
  have hcost := mul_le_mul_of_nonneg_right hmargin (sq_nonneg m)
  dsimp only [c] at hcpow hcost
  nlinarith only [hcpow, hbpow, hcost]

/-- Under the radical-free census, each order with odd part at least
`2^90` fits a sixteenth of the uniform per-order dyadic budget from exponent
`25205` onward. -/
theorem weighted_g_le_g_two_pow_of_large_odd_part
    (hcensus : RadicalFreeGroupCountBound) {n m : ℕ}
    (hm : 25205 ≤ m) (hn : 0 < n) (hnm : n < 2 ^ m) (hq90 : 2 ^ 90 ≤ oddPart n) :
    16 * 2 ^ m * g n ≤ g (2 ^ m) := by
  let a := n.factorization 2
  let q := oddPart n
  let b := Real.logb 2 (q : ℝ)
  have hq : Odd q := odd_oddPart hn.ne'
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have ha : 0 ≤ (a : ℝ) := Nat.cast_nonneg _
  have hmR : (25205 : ℝ) ≤ m := by exact_mod_cast hm
  have hb : 90 ≤ b := by
    change (90 : ℝ) ≤ Real.logb 2 (q : ℝ)
    rw [Real.le_logb_iff_rpow_le (by norm_num) hqR,
      show (90 : ℝ) = (↑(90 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast hq90
  have hab : (a : ℝ) + b ≤ m := by
    have hf : (2 : ℝ) ^ a * (q : ℝ) = (n : ℝ) := by exact_mod_cast two_pow_mul_oddPart n
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hnm.le
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show (0 : ℝ) < n by exact_mod_cast hn) hpow
    rw [← hf, Real.logb_mul (by positivity) hqR.ne', Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, mul_one] at hlog
    exact hlog
  have hcount := g_le_mul_sylow_profiles_of_radical_free_census hcensus hn hnm
  rw [sylow_product_eq_binary_mul_odd hn.ne'] at hcount
  let U := (14 : ℝ) * ((m : ℝ) + 1) ^ 2
  let O := b ^ 3 / 15
  have hcast : (g n : ℝ) ≤
      (2 : ℝ) ^ U * ((g (2 ^ a) : ℝ) * ↑(∏ p ∈ q.primeFactors, g (p ^ q.factorization p))) := by
    dsimp only [U]
    rw [show (14 : ℝ) * ((m : ℝ) + 1) ^ 2 = (↑(14 * (m + 1) ^ 2 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
    exact_mod_cast hcount
  have hbound {A : ℝ} (hA : (g (2 ^ a) : ℝ) ≤ (2 : ℝ) ^ A)
      (hexp : A + O + ((m : ℝ) + 4 + U) ≤ higmanExponent m) :
      (2 : ℝ) ^ ((m : ℝ) + 4) * (g n : ℝ) ≤ g (2 ^ m) := calc
    _ ≤ (2 : ℝ) ^ ((m : ℝ) + 4) * ((2 : ℝ) ^ U * ((2 : ℝ) ^ A * (2 : ℝ) ^ O)) :=
      mul_le_mul_of_nonneg_left (hcast.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul hA (odd_sylow_product_le_log_cubic hq)
          (Nat.cast_nonneg _) (by positivity)) (by positivity))) (by positivity)
    _ = (2 : ℝ) ^ (A + O + ((m : ℝ) + 4 + U)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans
      (higman_lower_bound (by omega))
  have hbudget : (m : ℝ) + 4 + U + 4 + (2 / 27 * (m : ℝ) ^ 3 - higmanExponent m) ≤
      15 * (m : ℝ) ^ 2 := by
    unfold higmanExponent
    dsimp only [U]
    nlinarith only [hmR, mul_nonneg (show 0 ≤ (m : ℝ) - 25205 by linarith only [hmR])
      (show 0 ≤ (m : ℝ) by positivity)]
  have hweight : (2 : ℝ) ^ ((m : ℝ) + 4) * (g n : ℝ) ≤ g (2 ^ m) := by
    by_cases hsmall : 4 * (a : ℝ) ≤ 3 * (m : ℝ)
    · apply hbound (dyadic_le_triangular_cubic a)
      have htri := triangular_mixed_cubic_le ha (by linarith only [hb]) hab hsmall
      have hsaving : 15 * (m : ℝ) ^ 2 ≤ (2 / 27 - 13 / 180) * (m : ℝ) ^ 3 := by
        have h := mul_le_mul_of_nonneg_right
          (show (15 : ℝ) ≤ (2 / 27 - 13 / 180) * m by linarith only [hmR])
          (sq_nonneg (m : ℝ))
        nlinarith only [h]
      dsimp only [O]
      linarith only [htri, hsaving, hbudget]
    by_cases hcheckpoint : 25017 ≤ a
    · apply hbound (dyadic_le_sims_cubic hcheckpoint)
      have hsims := sims_mixed_cubic_le ha hab (le_of_not_ge hsmall) hb
      dsimp only [O]
      linarith only [hsims, hbudget]
    · have hmono : (g (2 ^ a) : ℝ) ≤ g (2 ^ (25017 : ℕ)) := by
        exact_mod_cast (g_pow_mono (r := a) (s := 25017) (by omega))
      apply hbound (hmono.trans (dyadic_le_sims_cubic (a := 25017) le_rfl))
      have hplateau := sims_checkpoint_cubic_le (show 0 ≤ b by linarith only [hb])
        (show b ≤ (m : ℝ) / 4 by linarith only [hab, le_of_not_ge hsmall]) hmR
      dsimp only [O]
      push_cast
      linarith only [hplateau, hbudget]
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast, show (4 : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num, mul_comm ((2 : ℝ) ^ m)] at hweight
  exact_mod_cast hweight

/-- The pointwise comparison in the explicit large odd-part range. -/
theorem g_le_g_two_pow_of_large_odd_part
    (hcensus : RadicalFreeGroupCountBound) {n m : ℕ}
    (hm : 25205 ≤ m) (hn : 0 < n) (hnm : n < 2 ^ m) (hq90 : 2 ^ 90 ≤ oddPart n) :
    g n ≤ g (2 ^ m) :=
  (Nat.le_mul_of_pos_left _ (by positivity)).trans
    (weighted_g_le_g_two_pow_of_large_odd_part hcensus hm hn hnm hq90)

end Erdos1160

/-- info: 'Erdos1160.weighted_g_le_g_two_pow_of_large_odd_part' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weighted_g_le_g_two_pow_of_large_odd_part
