module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Occupied breadth in the finite binary third-rank count -/

@[expose] public section

namespace Erdos1160.Higman

theorem finite_third_core_fraction {s z : ℝ} (hz : 65536≤z) (hs : 0≤s)
    (hsq : s^2≤3*z) : 140*s≤z := by
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0<140*s+z by linarith only [hz,hs])
  nlinarith only [hp,hsq,mul_nonneg (show 0≤z by linarith only [hz]) (sub_nonneg.mpr hz)]

theorem finite_third_outside_pairs {d s z : ℝ} (hz : 65536≤z) (hs : 140*s≤z)
    (hd : 199*z≤100*d) : (49/25:ℝ)*z^2≤(d-s)*(d-s-1)/2 := by
  have hh : (1981/1000:ℝ)*z≤d-s-1 := by linarith only [hs,hd,hz]
  have hp := mul_nonneg (sub_nonneg.mpr hh) (show 0≤d-s-1+(1981/1000)*z by linarith only [hh,hz])
  nlinarith only [hp,hh,hz,sq_nonneg z]

/-- The ordered leading sites and all higher pairs cost at most seven fifths of
the squared rank complement for each breadth dimension. -/
theorem finite_third_ordered_cost {z r s F H T B : ℝ}
    (hz : 0≤z) (hr : 0≤r) (hs : 0≤s) (hF : 0≤F) (hH : 0≤H) (hB : 0≤B)
    (hn : r+H≤z) (hsmall : 128*(s+2)≤z) (hss : s*(s+1)≤2*r+4*(s+2))
    (hfan : 3*F≤2*(s+1)*(r+s+2)) (hh : H≤s*B) (ht : 2*T≤H^2) :
    F*H+s*T≤(7/5:ℝ)*z^2*B := by
  have hsu : s*(s+1)≤2*r+z/32 := by linarith only [hsmall,hss]
  have hsr : r+s+2≤r+z/128 := by linarith only [hsmall]
  have hprod := mul_le_mul hsu hsr (by linarith only [hr,hs]) (by linarith only [hr,hz])
  have hfs : 3*F*s≤4*r^2+z^2/8 := by
    nlinarith only [hprod,mul_le_mul_of_nonneg_right hfan hs,
      mul_nonneg (show 0≤z-r by linarith only [hn,hH]) hz,sq_nonneg z]
  have hcost : F*s+s^2*H/2≤(7/5:ℝ)*z^2 := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hn) (show 0≤z+r+H by linarith only [hz,hr,hH])
    have h₂ := mul_nonneg (show 0≤z-H by linarith only [hn,hr]) hz
    nlinarith only [hfs,h₁,h₂,mul_nonneg hr hH,sq_nonneg H,sq_nonneg z,
      mul_le_mul_of_nonneg_right hsu hH,mul_nonneg hs hH]
  have hHT : 2*T≤s*B*H := by nlinarith only [ht,mul_le_mul_of_nonneg_right hh hH]
  nlinarith only [mul_le_mul_of_nonneg_left hh hF,mul_le_mul_of_nonneg_left hHT hs,
    mul_le_mul_of_nonneg_right hcost hB]

theorem finite_third_high_credit {z d H B C Q : ℝ} (hz : 0≤z) (hd : 0≤d)
    (hhi : 100*d≤201*z) (hH : 0≤H) (hHz : H≤z) (hb : 10≤B)
    (hq : (49/25:ℝ)*z^2≤Q) (hcost : C≤(7/5:ℝ)*z^2*B) :
    d*(d-1)+C+H^2≤Q*B := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hhi) (show 0≤201*z+100*d by linarith only [hz,hd])
  have h₂ := mul_nonneg (sub_nonneg.mpr hHz) (show 0≤z+H by linarith only [hz,hH])
  nlinarith only [h₁,h₂,hd,hcost,mul_nonneg (sub_nonneg.mpr hq) (show 0≤B by linarith only [hb]),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg z),sq_nonneg z]

/-- The number of outside pairs also recovers two first-table rows at breadth three. -/
theorem finite_third_wide_pairs {d s z : ℝ} (hz : 65536≤z) (hs : 0≤s) (hsz : 140*s≤z)
    (hlo : 79*z≤40*d) (hhi : 40*d≤81*z) :
    (193/100:ℝ)*z^2≤(d-s)*(d-s-1)/2 ∧ d*(d-1)+(19/10:ℝ)*z^2≤3*((d-s)*(d-s-1)/2) := by
  have hz₀ : 0≤z := by linarith only [hz]
  have hd : 0≤d := by linarith only [hz,hlo]
  have hh : (1967/1000:ℝ)*z≤d-s-1 := by linarith only [hz,hlo,hsz]
  have ha := mul_nonneg (sub_nonneg.mpr hh) (show 0≤d-s-1+(1967/1000:ℝ)*z by linarith only [hh,hz])
  have hb := mul_nonneg (sub_nonneg.mpr hlo) (show 0≤40*d+79*z by linarith only [hz,hd])
  have hc := mul_le_mul hhi hsz (by linarith only [hs]) (by linarith only [hz])
  constructor
  · nlinarith only [ha,hh,hz,sq_nonneg z]
  · nlinarith only [hb,hc,hhi,mul_nonneg hz₀ (sub_nonneg.mpr hz),sq_nonneg s,hs]

theorem finite_third_wide_row {d s z : ℝ} (hz : 0≤z) (hs : 0≤s) (hsz : 140*s≤z)
    (hhi : 40*d≤81*z) : d*(d-1)/2≤(d-s)*(d-s-1)/2+z^2/64 := by
  have hc := mul_le_mul hhi hsz (by linarith only [hs]) (by linarith only [hz])
  nlinarith only [hc,sq_nonneg s,hs,sq_nonneg z]

theorem finite_third_wide_high_credit {z d H B C Q : ℝ} (hz : 0≤z) (hd : 0≤d)
    (hhi : 40*d≤81*z) (hH : 0≤H) (hHz : H≤z) (hb : 10≤B)
    (hq : (193/100:ℝ)*z^2≤Q) (hcost : C≤(7/5:ℝ)*z^2*B) :
    d*(d-1)+C+H^2≤Q*B := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hhi) (show 0≤81*z+40*d by linarith only [hz,hd])
  have h₂ := mul_nonneg (sub_nonneg.mpr hHz) (show 0≤z+H by linarith only [hz,hH])
  nlinarith only [h₁,h₂,hd,hcost,mul_nonneg (sub_nonneg.mpr hq) (show 0≤B by linarith only [hb]),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg z),sq_nonneg z]

/-- Each recovered breadth unit pays for one of the two required first-table rows.
A single excess bit pays for the other row when only one unit is recovered. -/
theorem finite_third_small_credit {z d s r H B K Q j : ℝ} (hj : j=1 ∨ j=2) (hz : 65536≤z)
    (hd : 0≤d) (hhi : 100*d≤201*z) (hs : 0≤s) (hsz : 140*s≤z)
    (hr : 0≤r) (hH : 0≤H) (ho : 2-j+r+H=z) (hb : j≤B) (hb' : B≤9)
    (hsq : s^2≤(1011/500:ℝ)*z) (hHshort : H≤s*(B-j)+36)
    (hK : K≤z*H) (hq : (49/25:ℝ)*z^2≤Q) :
    j*(d*(d-1)/2)+s*K+H^2≤r^2+Q*B := by
  have hz₀ : 0≤z := by linarith only [hz]
  have h₁ := mul_nonneg (sub_nonneg.mpr hhi) (show 0≤201*z+100*d by linarith only [hz₀,hd])
  have hjlo : 1≤j := by rcases hj with h | h <;> linarith only [h]
  have hHsmall : 17*H≤z := by
    nlinarith only [hHshort,mul_nonneg hs (sub_nonneg.mpr hb'),mul_nonneg hs (sub_nonneg.mpr hjlo),hsz,hz]
  have hrmin : 94*z≤100*r := by linarith only [ho,hHsmall,hjlo,hz]
  have h₂ := mul_nonneg (sub_nonneg.mpr hrmin) (show 0≤100*r+94*z by linarith only [hr,hz])
  have h₃ := mul_nonneg (sub_nonneg.mpr hHsmall) (show 0≤17*H+z by linarith only [hH,hz])
  have hm : s*H≤(1011/500:ℝ)*z*(B-j)+(36/140:ℝ)*z := by
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr hHshort),
      mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hb),hsz]
  have h₄ := mul_nonneg hz₀ (sub_nonneg.mpr hm)
  have h₅ := mul_nonneg hs (sub_nonneg.mpr hK)
  have h₆ := mul_nonneg (sub_nonneg.mpr hq) (show 0≤B by linarith only [hb,hjlo])
  rcases hj with rfl | rfl <;>
    nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,hd,mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hb'),sq_nonneg z]

theorem finite_third_wide_small_credit {z d s r H B K Q j : ℝ} (hj : j=1 ∨ j=2) (hz : 65536≤z)
    (hs : 0≤s) (hsz : 140*s≤z)
    (hr : 0≤r) (hH : 0≤H) (ho : 2-j+r+H=z) (hb : j≤B) (hb' : B≤6)
    (hsq : s^2≤(1011/500:ℝ)*z) (hHshort : H≤s*(B-j)+36)
    (hK : K≤z*H) (hq : (193/100:ℝ)*z^2≤Q)
    (hrow : d*(d-1)/2≤Q+z^2/64) :
    j*(d*(d-1)/2)+s*K+H^2≤r^2+Q*B := by
  have hz₀ : 0≤z := by linarith only [hz]
  have hjlo : 1≤j := by rcases hj with h | h <;> linarith only [h]
  have hHsmall : 17*H≤z := by
    nlinarith only [hHshort,mul_nonneg hs (sub_nonneg.mpr hb'),mul_nonneg hs (sub_nonneg.mpr hjlo),hsz,hz]
  have hrmin : 94*z≤100*r := by linarith only [ho,hHsmall,hjlo,hz]
  have h₂ := mul_nonneg (sub_nonneg.mpr hrmin) (show 0≤100*r+94*z by linarith only [hr,hz])
  have h₃ := mul_nonneg (sub_nonneg.mpr hHsmall) (show 0≤17*H+z by linarith only [hH,hz])
  have hm : s*H≤(1011/500:ℝ)*z*(B-j)+(36/140:ℝ)*z := by
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr hHshort),
      mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hb),hsz]
  have h₄ := mul_nonneg hz₀ (sub_nonneg.mpr hm)
  have h₅ := mul_nonneg hs (sub_nonneg.mpr hK)
  have h₆ := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hb)
  rcases hj with rfl | rfl <;>
    nlinarith only [hrow,h₂,h₃,h₄,h₅,h₆,mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hb'),sq_nonneg z]

end Erdos1160.Higman
