module

public import Erdos1160.SolvableChiefFactorEnvelope
import all Erdos1160.ChiefFactorLogBound
import Mathlib.Tactic.Linarith

/-! # A binary cubic bound for solvable groups of arbitrary parity -/

@[expose] public section

namespace Erdos1160

/-- Either parity has the stated sharp chief-factor log bound throughout a binary size interval. -/
theorem chiefFactorEnvelope_log_le_of_order_le_two_pow {w s : ℕ} (hpos : 0 < w) (hw : w ≤ 2^s) :
    Real.logb 2 (chiefFactorEnvelope w) ≤ (s : ℝ)^3/6+2*(s : ℝ)^2 := by
  let x := w.factorization 2
  let q := oddPart w
  let y := Real.logb 2 q
  have hq : Odd q := odd_oddPart hpos.ne'
  have hcard : 2^x*q = w := two_pow_mul_oddPart w
  have hx : 0 ≤ (x : ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ y := Real.logb_nonneg (by norm_num) (by exact_mod_cast hq.pos)
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hxy : (x : ℝ)+y ≤ s := by
    rw [show (x : ℝ)+y = Real.logb 2 w from (logb_two_pow_mul x q hq.pos.ne').symm.trans (by rw [hcard])]
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hpos),Real.rpow_natCast]
    exact_mod_cast hw
  have hc : (x : ℝ)^3+y^3 ≤ ((x : ℝ)+y)^3 := by
    nlinarith only [mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)]
  have hcube := hc.trans (pow_le_pow_left₀ (add_nonneg hx hy) hxy 3)
  have hprod : ((x : ℝ)+2/3*y)*((x : ℝ)+y) ≤ (s : ℝ)*(s : ℝ) :=
    mul_le_mul (by linarith) hxy (add_nonneg hx hy) hs
  have hlog := chiefFactorEnvelope_log_le (a := x) hq
  rw [hcard] at hlog
  change Real.logb 2 (chiefFactorEnvelope w) ≤ (x : ℝ)^3/6+y^3/15+
    2*((x : ℝ)+2/3*y)*((x : ℝ)+y) at hlog
  nlinarith only [hlog,hcube,hprod,pow_nonneg hy 3]

/-- The binary cubic allowance counts solvable groups of either parity at each bounded order. -/
theorem gWith_solvable_le_binary_cubic_of_order_le {w s : ℕ} (hpos : 0 < w) (hw : w ≤ 2^s) :
    gWith (fun W => Group.IsSolvable W) w ≤ 2^(s^3+2*s) := by
  have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have hsharp := chiefFactorEnvelope_log_le_of_order_le_two_pow hpos hw
  have hE : 0 < (chiefFactorEnvelope w : ℝ) := by exact_mod_cast chiefFactorEnvelope_pos hpos
  have hreal : (chiefFactorEnvelope w : ℝ) ≤ (2 : ℝ)^(s^3+2*s : ℕ) := by
    rw [←Real.rpow_natCast,←Real.logb_le_iff_le_rpow (by norm_num) hE]
    push_cast
    nlinarith only [hsharp,mul_nonneg hs (sq_nonneg ((s : ℝ)-6/5)),hs]
  exact (gWith_solvable_le_chiefFactorEnvelope w hpos).trans (by exact_mod_cast hreal)

end Erdos1160

/-- info: 'Erdos1160.gWith_solvable_le_binary_cubic_of_order_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_solvable_le_binary_cubic_of_order_le
