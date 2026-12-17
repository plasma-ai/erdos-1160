module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eight-wedge and raw costs at ordinary third height three -/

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
theorem third_eight_raw_real {m d : ℝ} (hm : 256 ≤ m) (hd : m ≤ 2*d) :
    let z := m-d
    let r := z-4
    let D := d*(d-1)/2
    let s := (r+57)/9
    z*D+d*z+s*(3*r+4)+9-D-r^2-(d-s)*(d-s-1)/2 ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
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
  let a0 : ℝ := 18225098/18225+18402944/243*y+578355200/81*y^2+8388608*(y+1/6)*y^2
  have h0 : 0 ≤ a0 := cubic_nonneg hy (by norm_num : (0:ℝ)<578355200/81) (by norm_num)
    (by norm_num : (18402944/243:ℝ)^2 ≤ 4*(18225098/18225)*(578355200/81))
  let a1 : ℝ := 723407/36450+279197/486*y+6730240/81*y^2+98304*(y+1/6)*y^2
  have h1 : 0 ≤ a1 := cubic_nonneg hy (by norm_num : (0:ℝ)<6730240/81) (by norm_num)
    (by norm_num : (279197/486:ℝ)^2 ≤ 4*(723407/36450)*(6730240/81))
  let a2 : ℝ := 2311/36450+529/486*y+26105/81*y^2+384*(y+1/6)*y^2
  have h2 : 0 ≤ a2 := cubic_nonneg hy (by norm_num : (0:ℝ)<26105/81) (by norm_num)
    (by norm_num : (529/486:ℝ)^2 ≤ 4*(2311/36450)*(26105/81))
  let a3 : ℝ := y^2*(3*y+3)/6
  have h3 : 0≤a3 := div_nonneg (mul_nonneg (sq_nonneg y) (by linarith only [hy])) (by norm_num)
  apply sub_nonneg.mp
  have hp := add_nonneg (add_nonneg (add_nonneg h0 (mul_nonneg h1 ht))
    (mul_nonneg h2 (sq_nonneg t))) (mul_nonneg h3 (pow_nonneg ht 3))
  convert hp using 1
  rw [hd',hm']
  dsimp only [a0,a1,a2,a3]
  ring

/-- The eight-wedge row fits throughout the middle-rank band. -/
theorem third_eight_wedge_real {m d : ℝ} (hm : 256 ≤ m) (hd : m ≤ 2*d) :
    let z := m-d
    let r := z-3
    let D := d*(d-1)/2
    (z-8)*D+d*z+r^2+144*d+30*r+49 ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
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
  let a0 : ℝ := 12082208/225+1117184/3*y+21659648/3*y^2+8388608*(y+1/6)*y^2
  have h0 : 0 ≤ a0 := cubic_nonneg hy (by norm_num : (0:ℝ)<21659648/3) (by norm_num)
    (by norm_num : (1117184/3:ℝ)^2 ≤ 4*(12082208/225)*(21659648/3))
  let a1 : ℝ := 118336/225+9100/3*y+83712*y^2+98304*(y+1/6)*y^2
  have h1 : 0 ≤ a1 := cubic_nonneg hy (by norm_num : (0:ℝ)<83712) (by norm_num)
    (by norm_num : (9100/3:ℝ)^2 ≤ 4*(118336/225)*(83712))
  let a2 : ℝ := 278/225+37/6*y+647/2*y^2+384*(y+1/6)*y^2
  have h2 : 0 ≤ a2 := cubic_nonneg hy (by norm_num : (0:ℝ)<647/2) (by norm_num)
    (by norm_num : (37/6:ℝ)^2 ≤ 4*(278/225)*(647/2))
  let a3 : ℝ := y^2*(3*y+3)/6
  have h3 : 0≤a3 := div_nonneg (mul_nonneg (sq_nonneg y) (by linarith only [hy])) (by norm_num)
  apply sub_nonneg.mp
  have hp := add_nonneg (add_nonneg (add_nonneg h0 (mul_nonneg h1 ht))
    (mul_nonneg h2 (sq_nonneg t))) (mul_nonneg h3 (pow_nonneg ht 3))
  convert hp using 1
  rw [hd',hm']
  dsimp only [a0,a1,a2,a3]
  ring

/-- Two breadth credits pay the raw row after accounting for its actual generating rank. -/
theorem third_eight_binary_real {m d : ℝ} (hm : 256 ≤ m) (hd : m ≤ 2*d) :
    let z := m-d
    let r := z-3
    let D := d*(d-1)/2
    let s := (r+57)/9
    z*D+d*z+s*(3*r+4)+9-r^2-(d-s)*(d-s-1) ≤ (2/27:ℝ)*(m+1)^3-(4/9:ℝ)*(m+1)^2+(2/9:ℝ)*(m+1)-2-m-1-(4*m+m/28*(2*m-d+3)) := by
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
  let a0 : ℝ := 2146999/5103+132910336/1701*y+578977792/81*y^2+8388608*(y+1/6)*y^2
  have h0 : 0 ≤ a0 := cubic_nonneg hy (by norm_num : (0:ℝ)<578977792/81) (by norm_num)
    (by norm_num : (132910336/1701:ℝ)^2 ≤ 4*(2146999/5103)*(578977792/81))
  let a1 : ℝ := 496025/20412+1023053/1701*y+6735104/81*y^2+98304*(y+1/6)*y^2
  have h1 : 0 ≤ a1 := cubic_nonneg hy (by norm_num : (0:ℝ)<6735104/81) (by norm_num)
    (by norm_num : (1023053/1701:ℝ)^2 ≤ 4*(496025/20412)*(6735104/81))
  let a2 : ℝ := 457/5103+7873/6804*y+52229/162*y^2+384*(y+1/6)*y^2
  have h2 : 0 ≤ a2 := cubic_nonneg hy (by norm_num : (0:ℝ)<52229/162) (by norm_num)
    (by norm_num : (7873/6804:ℝ)^2 ≤ 4*(457/5103)*(52229/162))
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
