module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eight-wedge and raw costs at ordinary third height two -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem cubic_nonneg {y a b c e : ℝ} (hy : 0 ≤ y+1/6) (hc : 0<c) (he : 0≤e)
    (hab : b^2 ≤ 4*a*c) : 0 ≤ a+b*y+c*y^2+e*(y+1/6)*y^2 := by
  have hquad : 0 ≤ a+b*y+c*y^2 := by
    by_contra! hn
    nlinarith only [mul_neg_of_pos_of_neg hc hn,hab,sq_nonneg (2*c*y+b)]
  exact add_nonneg hquad (mul_nonneg (mul_nonneg he hy) (sq_nonneg y))

/-- The raw row stays within the logarithmic profile budget at every exponent from 256. -/
theorem third_four_raw_real {m d : ℝ} (hm : 256 ≤ m) (hd : m ≤ 2*d) :
    let z := m-d
    let r := z-3
    let D := d*(d-1)/2
    let s := (z+54)/9
    z*D+d*z+s*(2*r+2)+4-D-r^2-(d-s)*(d-s-1)/2 ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  dsimp only
  let y := d/m-2/3
  let t := m-256
  have hmpos : 0<m := by linarith only [hm]
  have hy : 0 ≤ y+1/6 := by
    dsimp only [y]
    have h := (le_div_iff₀ hmpos).mpr (show (1/2:ℝ)*m ≤ d by linarith only [hd])
    linarith only [h]
  have hd' : d=(256+t)*(y+2/3) := by dsimp [y,t]; field_simp; ring
  have ht : 0≤t := sub_nonneg.mpr hm
  have hm' : m=256+t := by dsimp [t]; ring
  let a0 : ℝ := 43431698/18225+16766336/243*y+578945024/81*y^2+8388608*(y+1/6)*y^2
  have h0 : 0 ≤ a0 := cubic_nonneg hy (by norm_num : (0:ℝ)<578945024/81) (by norm_num)
    (by norm_num : (16766336/243:ℝ)^2 ≤ 4*(43431698/18225)*(578945024/81))
  let a1 : ℝ := 1039007/36450+257195/486*y+6734848/81*y^2+98304*(y+1/6)*y^2
  have h1 : 0 ≤ a1 := cubic_nonneg hy (by norm_num : (0:ℝ)<6734848/81) (by norm_num)
    (by norm_num : (257195/486:ℝ)^2 ≤ 4*(1039007/36450)*(6734848/81))
  let a2 : ℝ := 2761/36450+493/486*y+26114/81*y^2+384*(y+1/6)*y^2
  have h2 : 0 ≤ a2 := cubic_nonneg hy (by norm_num : (0:ℝ)<26114/81) (by norm_num)
    (by norm_num : (493/486:ℝ)^2 ≤ 4*(2761/36450)*(26114/81))
  let a3 : ℝ := y^2*(3*y+3)/6
  have h3 : 0≤a3 := div_nonneg (mul_nonneg (sq_nonneg y) (by linarith only [hy])) (by norm_num)
  apply sub_nonneg.mp
  have hp := add_nonneg (add_nonneg (add_nonneg h0 (mul_nonneg h1 ht))
    (mul_nonneg h2 (sq_nonneg t))) (mul_nonneg h3 (pow_nonneg ht 3))
  convert hp using 1
  rw [hd',hm']
  dsimp only [a0,a1,a2,a3]
  ring

/-- The wedge row stays within the logarithmic profile budget at every exponent from 256. -/
theorem third_four_wedge_real {m d : ℝ} (hm : 256 ≤ m) (hd : m ≤ 2*d) :
    let z := m-d
    let r := z-3
    let D := d*(d-1)/2
    d*z+2*r+4+(r-8)*D+r^2+18*d*8+2*(D-r)+20*r+20 ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  dsimp only
  let y := d/m-2/3
  let t := m-256
  have hmpos : 0<m := by linarith only [hm]
  have hy : 0 ≤ y+1/6 := by
    dsimp only [y]
    have h := (le_div_iff₀ hmpos).mpr (show (1/2:ℝ)*m ≤ d by linarith only [hd])
    linarith only [h]
  have hd' : d=(256+t)*(y+2/3) := by dsimp [y,t]; field_simp; ring
  have ht : 0≤t := sub_nonneg.mpr hm
  have hm' : m=256+t := by dsimp [t]; ring
  let a0 : ℝ := 15530683/225+1240192/3*y+21757952/3*y^2+8388608*(y+1/6)*y^2
  have h0 : 0 ≤ a0 := cubic_nonneg hy (by norm_num : (0:ℝ)<21757952/3) (by norm_num)
    (by norm_num : (1240192/3:ℝ)^2 ≤ 4*(15530683/225)*(21757952/3))
  let a1 : ℝ := 144611/225+20185/6*y+83968*y^2+98304*(y+1/6)*y^2
  have h1 : 0 ≤ a1 := cubic_nonneg hy (by norm_num : (0:ℝ)<83968) (by norm_num)
    (by norm_num : (20185/6:ℝ)^2 ≤ 4*(144611/225)*(83968))
  let a2 : ℝ := 328/225+41/6*y+324*y^2+384*(y+1/6)*y^2
  have h2 : 0 ≤ a2 := cubic_nonneg hy (by norm_num : (0:ℝ)<324) (by norm_num)
    (by norm_num : (41/6:ℝ)^2 ≤ 4*(328/225)*(324))
  let a3 : ℝ := y^2*(3*y+3)/6
  have h3 : 0≤a3 := div_nonneg (mul_nonneg (sq_nonneg y) (by linarith only [hy])) (by norm_num)
  apply sub_nonneg.mp
  have hp := add_nonneg (add_nonneg (add_nonneg h0 (mul_nonneg h1 ht))
    (mul_nonneg h2 (sq_nonneg t))) (mul_nonneg h3 (pow_nonneg ht 3))
  convert hp using 1
  rw [hd',hm']
  dsimp only [a0,a1,a2,a3]
  ring

end Erdos1160.Higman
