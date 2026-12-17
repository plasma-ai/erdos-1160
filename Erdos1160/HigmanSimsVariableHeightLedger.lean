module

public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-! # The small-core charge at variable ordinary third height -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem pair_loss_le {d s : ℕ} (hs : s≤d) :
    d.choose 2 ≤ (d-s).choose 2+d*s := by
  have hh : (d.choose 2:ℕ) ≤ ((d-s).choose 2:ℝ)+(d:ℝ)*s := by
    rw [Nat.cast_choose_two,Nat.cast_choose_two,Nat.cast_sub hs]
    nlinarith only [sq_nonneg (s:ℝ),Nat.cast_nonneg (α := ℝ) s]
  exact_mod_cast hh

/-- A core with squared size at most three times the order complement fits the raw chart,
uniformly up to one quarter of the square root of that complement in third height. -/
theorem variable_height_small_core_cost {z d r s H K x B E : ℕ} (hz : 3072≤z)
    (hd : d≤5*z) (hsd : s≤d) (hs : s^2≤3*z) (hH : 16*H^2≤z) (hK : K≤H^2)
    (hr : r+H≤z) (horder : x≤1 → r+H+x=z) (hcredit : 2≤x+B)
    (hraw : E+x*d.choose 2+r^2+(d-s).choose 2*B ≤
      z*d.choose 2+d*z+s*(r*H+K)+H^2) :
    2*E+4*d.choose 2 ≤ 2*(z*d.choose 2+d*z)+z^2 := by
  let D := d.choose 2
  let Q := (d-s).choose 2
  change E+x*D+r^2+Q*B ≤ z*D+d*z+s*(r*H+K)+H^2 at hraw
  have hsH : 16*(s*H)≤7*z := by
    have hp := Nat.mul_le_mul hs hH
    have hsq : (16*(s*H))^2≤(7*z)^2 := by nlinarith only [hp,Nat.zero_le (z^2)]
    exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hsq
  have hmix : 2*(s*(r*H+K)+H^2) ≤ z^2 := by
    have h1 := Nat.mul_le_mul_left s hK
    have h2 := Nat.mul_le_mul_left (s*H) hr
    have h3 := Nat.mul_le_mul_right z hsH
    nlinarith only [h1,h2,h3,hH,Nat.mul_le_mul_right z (by omega : 1≤z)]
  have hsave : 2*D≤x*D+r^2+Q*B := by
    by_cases hx : 2≤x
    · exact (Nat.mul_le_mul_right D hx).trans (by omega)
    have hh := horder (by omega)
    have hs32 : 32*s≤z := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
      nlinarith only [hs,Nat.mul_le_mul_right z hz]
    have hH' : H≤H^2 := by
      cases H with
      | zero => decide
      | succ k => simp [sq]
    have hr' : 3*z≤4*r := by omega
    have hds : 2*(d*s)≤r^2 := by
      have hmul := Nat.mul_le_mul hd hs32
      have hpow := Nat.pow_le_pow_left hr' 2
      nlinarith only [hmul,hpow,Nat.zero_le (z^2)]
    have hp := pair_loss_le hsd
    change D ≤ Q+d*s at hp
    have hQD : Q≤D := Nat.choose_le_choose 2 (Nat.sub_le ..)
    have hq := Nat.mul_le_mul_left Q hcredit
    have hxd := Nat.mul_le_mul_left x hQD
    nlinarith only [hp,hds,hq,hxd]
  change 2*E+4*D ≤ 2*(z*D+d*z)+z^2
  omega

end Erdos1160.Higman
