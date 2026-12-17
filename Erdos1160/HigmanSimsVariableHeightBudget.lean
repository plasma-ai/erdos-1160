module

import all Erdos1160.HigmanSimsThirdSixteenBudget
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Quadratic digit allowances for variable ordinary third height -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Two triangular-row credits leave half the squared order complement for mixed digits. -/
theorem variable_height_subset_real {m d : ℝ} (hm : 3072 ≤ m) (hd : m ≤ 2*d) :
    let z := m-d
    let D := d*(d-1)/2
    (z-2)*D+d*z+z^2/2 ≤ (2/27:ℝ)*(m+1)^3-(4/9:ℝ)*(m+1)^2+(2/9:ℝ)*(m+1)-2-m-1-(4*m+d+m/28*(2*(m-d)+3)) := by
  dsimp only
  let y := d/m-2/3
  let t := m-3072
  have hmpos : 0<m := by linarith only [hm]
  have hy : 0 ≤ y+1/6 := by
    dsimp only [y]
    have h := (le_div_iff₀ hmpos).mpr (show (1/2:ℝ)*m ≤ d by linarith only [hd])
    linarith only [h]
  have hd' : d=(3072+t)*(y+2/3) := by dsimp [y,t]; field_simp; ring
  have ht : 0≤t := sub_nonneg.mpr hm
  have hm' : m=3072+t := by dsimp [t]; ring
  let a0 : ℝ := 7517867/27+125786112/7*y+12089032704*y^2+14495514624*(y+1/6)*y^2
  have h0 : 0 ≤ a0 := cubic_nonneg hy (by norm_num : (0:ℝ)<12089032704) (by norm_num)
    (by norm_num : (125786112/7:ℝ)^2 ≤ 4*(7517867/27)*(12089032704))
  let a1 : ℝ := 47417/252+81906/7*y+11802624*y^2+14155776*(y+1/6)*y^2
  have h1 : 0 ≤ a1 := cubic_nonneg hy (by norm_num : (0:ℝ)<11802624) (by norm_num)
    (by norm_num : (81906/7:ℝ)^2 ≤ 4*(47417/252)*(11802624))
  let a2 : ℝ := 2/63+40/21*y+3841*y^2+4608*(y+1/6)*y^2
  have h2 : 0 ≤ a2 := cubic_nonneg hy (by norm_num : (0:ℝ)<3841) (by norm_num)
    (by norm_num : (40/21:ℝ)^2 ≤ 4*(2/63)*(3841))
  let a3 : ℝ := y^2*(3*y+3)/6
  have h3 : 0≤a3 := div_nonneg (mul_nonneg (sq_nonneg y) (by linarith only [hy])) (by norm_num)
  apply sub_nonneg.mp
  have hp := add_nonneg (add_nonneg (add_nonneg h0 (mul_nonneg h1 ht))
    (mul_nonneg h2 (sq_nonneg t))) (mul_nonneg h3 (pow_nonneg ht 3))
  convert hp using 1
  rw [hd',hm']
  dsimp only [a0,a1,a2,a3]
  ring

/-- Below the critical rank band, the cubic rank gap pays all mixed sites, with no core restriction. -/
theorem variable_height_low_rank_real {m d z H E : ℝ} (hz : 3072≤z) (hd : 0≤d)
    (hdz : d+z=m) (hlo : 3*d≤5*z) (hsize : 16*H^2≤z)
    (hE : E ≤ z*d^2/2+d*z+d*z*H+H^2) : E ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  let y := d-2*z
  have hz0 : 0≤z := by linarith only [hz]
  have hgap : (2/27:ℝ)*m^3-z*d^2/2=(z+4*d)*y^2/54 := by rw [←hdz]; dsimp [y]; ring
  have hysq : z^2 ≤ 9*y^2 := by
    have hy : 3*y≤-z := by dsimp [y]; linarith only [hlo]
    have h := mul_nonneg_of_nonpos_of_nonpos (show 3*y+z≤0 by linarith only [hy])
      (show 3*y-z≤0 by linarith only [hy,hz0])
    nlinarith only [h]
  have hHsmall : 128*H≤z := by
    by_contra! hn
    nlinarith only [mul_pos (sub_pos.mpr hn) (show 0<128*H+z by linarith only [hn,hz]),hsize,
      mul_le_mul_of_nonneg_right hz hz0]
  have hm3 : m^2≤9*z^2 := by
    have hm : m≤3*z := by linarith only [hlo,hdz,hz0]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0≤3*z+m by linarith only [hdz,hd,hz0])]
  have hdz' : d*z≤2*z^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hlo hz0,sq_nonneg z]
  have hgap' := mul_le_mul_of_nonneg_left hysq (show 0≤z+4*d by positivity)
  have hcharge := mul_le_mul_of_nonneg_left hHsmall (mul_nonneg hd hz0)
  nlinarith only [hE,hgap,hgap',hcharge,hsize,hm3,hdz',mul_nonneg hd (sq_nonneg z),
    mul_le_mul_of_nonneg_right hz (sq_nonneg z),mul_le_mul_of_nonneg_right hz hz0]

/-- Above five times the order complement, the cubic rank gap also pays unrestricted mixed sites. -/
theorem variable_height_high_rank_real {m d z H E : ℝ} (hz : 3072≤z)
    (hdz : d+z=m) (hhi : 5*z≤d) (hsize : 16*H^2≤z)
    (hE : E ≤ z*d^2/2+d*z+d*z*H+H^2) : E ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  let y := d-2*z
  have hz0 : 0≤z := by linarith only [hz]
  have hd0 : 0≤d := by linarith only [hhi,hz0]
  have hgap : (2/27:ℝ)*m^3-z*d^2/2=(z+4*d)*y^2/54 := by rw [←hdz]; dsimp [y]; ring
  have hysq : d^2≤4*y^2 := by
    have hy : d≤2*y := by dsimp [y]; linarith only [hhi,hz0]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy) (show 0≤2*y+d by linarith only [hy,hd0])]
  have hHsmall : 128*H≤z := by
    by_contra! hn
    nlinarith only [mul_pos (sub_pos.mpr hn) (show 0<128*H+z by linarith only [hn,hz]),hsize,
      mul_le_mul_of_nonneg_right hz hz0]
  have hm2 : m^2≤4*d^2 := by
    have hm : m≤2*d := by linarith only [hhi,hdz,hz0]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hm) (show 0≤2*d+m by linarith only [hdz,hd0,hz0])]
  have hzd : z≤d := by linarith only [hhi,hz0]
  have hprod := mul_le_mul_of_nonneg_left (mul_le_mul hzd hzd hz0 hd0) hd0
  have hc := mul_le_mul_of_nonneg_left hHsmall (mul_nonneg hd0 hz0)
  have he := mul_le_mul_of_nonneg_left hysq hd0
  nlinarith only [hE,hgap,hm2,hprod,hc,he,hsize,mul_nonneg hz0 (sq_nonneg y),
    mul_le_mul_of_nonneg_left hzd hd0,mul_le_mul_of_nonneg_right (hz.trans hzd) (sq_nonneg d),
    mul_le_mul_of_nonneg_right (hz.trans hzd) hd0,hzd]

end Erdos1160.Higman
