module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eight-wedge and raw costs at ordinary third height four -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem cubic_nonneg {y a b c e : ℝ} (hy : 0 ≤ y+1/6) (hc : 0<c) (he : 0≤e)
    (hab : b^2 ≤ 4*a*c) : 0 ≤ a+b*y+c*y^2+e*(y+1/6)*y^2 := by
  have hquad : 0 ≤ a+b*y+c*y^2 := by
    by_contra! hn
    nlinarith only [mul_neg_of_pos_of_neg hc hn,hab,sq_nonneg (2*c*y+b)]
  exact add_nonneg hquad (mul_nonneg (mul_nonneg he hy) (sq_nonneg y))

/-- One abelianization excess bit pays the small-core row. -/
theorem third_sixteen_raw_real {m d : ℝ} (hm : 256 ≤ m) (hd : m ≤ 2*d) :
    let z := m-d
    let r := z-5
    let D := d*(d-1)/2
    let s := (r+57)/9
    z*D+d*z+s*(4*r+8)+16-D-r^2-(d-s)*(d-s-1)/2 ≤ (2/27:ℝ)*(m+1)^3-(4/9:ℝ)*(m+1)^2+(2/9:ℝ)*(m+1)-2-m-1-(4*m+d+m/28*(2*(m-d)+3)) := by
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
  let a0 : ℝ := 14735300/5103+147707264/1701*y+577765376/81*y^2+8388608*(y+1/6)*y^2
  have h0 : 0 ≤ a0 := cubic_nonneg hy (by norm_num : (0:ℝ)<577765376/81) (by norm_num)
    (by norm_num : (147707264/1701:ℝ)^2 ≤ 4*(14735300/5103)*(577765376/81))
  let a1 : ℝ := 875995/20412+2228651/3402*y+6725632/81*y^2+98304*(y+1/6)*y^2
  have h1 : 0 ≤ a1 := cubic_nonneg hy (by norm_num : (0:ℝ)<6725632/81) (by norm_num)
    (by norm_num : (2228651/3402:ℝ)^2 ≤ 4*(875995/20412)*(6725632/81))
  let a2 : ℝ := 638/5103+2099/1701*y+26096/81*y^2+384*(y+1/6)*y^2
  have h2 : 0 ≤ a2 := cubic_nonneg hy (by norm_num : (0:ℝ)<26096/81) (by norm_num)
    (by norm_num : (2099/1701:ℝ)^2 ≤ 4*(638/5103)*(26096/81))
  let a3 : ℝ := y^2*(3*y+3)/6
  have h3 : 0≤a3 := div_nonneg (mul_nonneg (sq_nonneg y) (by linarith only [hy])) (by norm_num)
  apply sub_nonneg.mp
  have hp := add_nonneg (add_nonneg (add_nonneg h0 (mul_nonneg h1 ht))
    (mul_nonneg h2 (sq_nonneg t))) (mul_nonneg h3 (pow_nonneg ht 3))
  convert hp using 1
  rw [hd',hm']
  dsimp only [a0,a1,a2,a3]
  ring

/-- Two breadth credits pay the small-core row at zero excess. -/
theorem third_sixteen_binary_real {m d : ℝ} (hm : 256 ≤ m) (hd : m ≤ 2*d) :
    let z := m-d
    let r := z-4
    let D := d*(d-1)/2
    let s := (r+57)/9
    z*D+d*z+s*(4*r+8)+16-r^2-(d-s)*(d-s-1) ≤ (2/27:ℝ)*(m+1)^3-(4/9:ℝ)*(m+1)^2+(2/9:ℝ)*(m+1)-2-m-1-(4*m+d+m/28*(2*(m-d)+3)) := by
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
  let a0 : ℝ := 2227777/5103+147966208/1701*y+578387968/81*y^2+8388608*(y+1/6)*y^2
  have h0 : 0 ≤ a0 := cubic_nonneg hy (by norm_num : (0:ℝ)<578387968/81) (by norm_num)
    (by norm_num : (147966208/1701:ℝ)^2 ≤ 4*(2227777/5103)*(578387968/81))
  let a1 : ℝ := 555941/20412+1129673/1701*y+6730496/81*y^2+98304*(y+1/6)*y^2
  have h1 : 0 ≤ a1 := cubic_nonneg hy (by norm_num : (0:ℝ)<6730496/81) (by norm_num)
    (by norm_num : (1129673/1701:ℝ)^2 ≤ 4*(555941/20412)*(6730496/81))
  let a2 : ℝ := 1031/10206+2155/1701*y+52211/162*y^2+384*(y+1/6)*y^2
  have h2 : 0 ≤ a2 := cubic_nonneg hy (by norm_num : (0:ℝ)<52211/162) (by norm_num)
    (by norm_num : (2155/1701:ℝ)^2 ≤ 4*(1031/10206)*(52211/162))
  let a3 : ℝ := y^2*(3*y+3)/6
  have h3 : 0≤a3 := div_nonneg (mul_nonneg (sq_nonneg y) (by linarith only [hy])) (by norm_num)
  apply sub_nonneg.mp
  have hp := add_nonneg (add_nonneg (add_nonneg h0 (mul_nonneg h1 ht))
    (mul_nonneg h2 (sq_nonneg t))) (mul_nonneg h3 (pow_nonneg ht 3))
  convert hp using 1
  rw [hd',hm']
  dsimp only [a0,a1,a2,a3]
  ring

/-- Two abelianization excess bits pay for the core at every second rank. -/
theorem third_sixteen_extra_real {m d : ℝ} (hm : 256 ≤ m) (hd : m ≤ 2*d) :
    let z := m-d
    let D := d*(d-1)/2
    (z-2)*D+d*z+2*m ≤ (2/27:ℝ)*(m+1)^3-(4/9:ℝ)*(m+1)^2+(2/9:ℝ)*(m+1)-2-m-1-(4*m+d+m/28*(2*(m-d)+3)) := by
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
  let a0 : ℝ := 650861/189+717312/7*y+21266432/3*y^2+8388608*(y+1/6)*y^2
  have h0 : 0 ≤ a0 := cubic_nonneg hy (by norm_num : (0:ℝ)<21266432/3) (by norm_num)
    (by norm_num : (717312/7:ℝ)^2 ≤ 4*(650861/189)*(21266432/3))
  let a1 : ℝ := 9025/252+5618/7*y+82688*y^2+98304*(y+1/6)*y^2
  have h1 : 0 ≤ a1 := cubic_nonneg hy (by norm_num : (0:ℝ)<82688) (by norm_num)
    (by norm_num : (5618/7:ℝ)^2 ≤ 4*(9025/252)*(82688))
  let a2 : ℝ := 11/126+11/7*y+643/2*y^2+384*(y+1/6)*y^2
  have h2 : 0 ≤ a2 := cubic_nonneg hy (by norm_num : (0:ℝ)<643/2) (by norm_num)
    (by norm_num : (11/7:ℝ)^2 ≤ 4*(11/126)*(643/2))
  let a3 : ℝ := y^2*(3*y+3)/6
  have h3 : 0≤a3 := div_nonneg (mul_nonneg (sq_nonneg y) (by linarith only [hy])) (by norm_num)
  apply sub_nonneg.mp
  have hp := add_nonneg (add_nonneg (add_nonneg h0 (mul_nonneg h1 ht))
    (mul_nonneg h2 (sq_nonneg t))) (mul_nonneg h3 (pow_nonneg ht 3))
  convert hp using 1
  rw [hd',hm']
  dsimp only [a0,a1,a2,a3]
  ring

/-- Eight wedges pay the large-core row. -/
theorem third_sixteen_wedge_real {m d : ℝ} (hm : 256 ≤ m) (hd : m ≤ 2*d) :
    let z := m-d
    let r := z-4
    let D := d*(d-1)/2
    (z-8)*D+d*z+r^2+144*d+40*r+96 ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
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
  let a0 : ℝ := 11932208/225+1123328/3*y+21659648/3*y^2+8388608*(y+1/6)*y^2
  have h0 : 0 ≤ a0 := cubic_nonneg hy (by norm_num : (0:ℝ)<21659648/3) (by norm_num)
    (by norm_num : (1123328/3:ℝ)^2 ≤ 4*(11932208/225)*(21659648/3))
  let a1 : ℝ := 117736/225+9124/3*y+83712*y^2+98304*(y+1/6)*y^2
  have h1 : 0 ≤ a1 := cubic_nonneg hy (by norm_num : (0:ℝ)<83712) (by norm_num)
    (by norm_num : (9124/3:ℝ)^2 ≤ 4*(117736/225)*(83712))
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

end Erdos1160.Higman
