module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed-site and breadth credits at finite rank complements -/

@[expose] public section

namespace Erdos1160.Higman

theorem finite_core_fraction {z s : ℝ} (hz : 4000000≤z) (hs : 0≤s) (h : s^2≤3*z) :
    1000*s≤z := by
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0<1000*s+z by linarith only [hz,hs])
  nlinarith only [hp,h,mul_nonneg (show 0≤z by linarith only [hz]) (sub_nonneg.mpr hz)]

theorem finite_core_fraction_five_hundred {z s : ℝ} (hz : 900000≤z) (hs : 0≤s) (h : s^2≤3*z) :
    500*s≤z := by
  by_contra! hn
  have hp := mul_pos (sub_pos.mpr hn) (show 0<500*s+z by linarith only [hz,hs])
  nlinarith only [hp,h,mul_nonneg (show 0≤z by linarith only [hz]) (sub_nonneg.mpr hz)]

theorem finite_outside_pairs_of_core_fraction {d s z : ℝ} (hz : 900000≤z) (hs : 500*s≤z) (hd : 5*z≤3*d) :
    (27/20:ℝ)*z^2≤(d-s)*(d-s-1)/2 := by
  have hh : (33/20)*z≤d-s-1 := by linarith only [hz,hs,hd]
  have hp := mul_nonneg (sub_nonneg.mpr hh) (show 0≤d-s-1+(33/20)*z by linarith only [hh,hz])
  nlinarith only [hh,hz,hp,sq_nonneg z]

theorem finite_outside_pairs {d s z : ℝ} (hz : 4000000≤z) (hs : 1000*s≤z) (hd : 5*z≤3*d) :
    (27/20:ℝ)*z^2≤(d-s)*(d-s-1)/2 := by
  exact finite_outside_pairs_of_core_fraction (by linarith only [hz]) (by linarith only [hz,hs]) hd

theorem finite_near_outside_pairs_of_core_fraction {d s z : ℝ} (hz : 900000≤z) (hs : 500*s≤z) (hd : 199*z≤100*d) :
    (197/100:ℝ)*z^2≤(d-s)*(d-s-1)/2 := by
  have hh : (1987/1000)*z≤d-s-1 := by linarith only [hz,hs,hd]
  have hp := mul_nonneg (sub_nonneg.mpr hh) (show 0≤d-s-1+(1987/1000)*z by linarith only [hh,hz])
  nlinarith only [hh,hz,hp,sq_nonneg z]

theorem finite_near_outside_pairs {d s z : ℝ} (hz : 4000000≤z) (hs : 1000*s≤z) (hd : 199*z≤100*d) :
    (197/100:ℝ)*z^2≤(d-s)*(d-s-1)/2 := by
  exact finite_near_outside_pairs_of_core_fraction (by linarith only [hz]) (by linarith only [hz,hs]) hd

/-- Seven occupied breadth dimensions suffice once the ordered mixed sites
and the outside first pairs are counted on the same chart. -/
theorem finite_high_breadth_credit {z d H B C Q : ℝ} (hz : 0≤z) (hd : 0≤d)
    (hhi : 100*d≤201*z) (hH : 0≤H) (hHz : H≤z) (hb : 7≤B)
    (hq : (197/100:ℝ)*z^2≤Q) (hcost : C≤(27/20:ℝ)*z^2*B) :
    d*(d-1)/2+C+H^2≤Q*B := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hhi) (show 0≤201*z+100*d by linarith only [hz,hd])
  have h₂ := mul_nonneg (sub_nonneg.mpr hHz) (show 0≤z+H by linarith only [hz,hH])
  nlinarith only [h₁,h₂,hd,hcost,mul_nonneg (sub_nonneg.mpr hq) (show 0≤B by linarith only [hb]),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg z),sq_nonneg z]

/-- For breadth at most six, the Jacobi bound on the elementary third factor
leaves one full unit of core occupancy in the tail estimate. -/
theorem finite_small_breadth_credit_of_core_fraction {z d s r H B K Q : ℝ} (hz : 900000≤z)
    (hd : 0≤d) (hhi : 100*d≤201*z) (hs : 0≤s) (hsz : 500*s≤z)
    (hr : 0≤r) (hH : 0≤H) (ho : 1+r+H=z) (hb : 1≤B) (hb' : B≤6)
    (hsq : s^2≤(201/100:ℝ)*z) (hHshort : H≤s*(B-1)+63)
    (hK : K≤z*H) (hq : (197/100:ℝ)*z^2≤Q) :
    d*(d-1)/2+s*K+H^2≤r^2+Q*B := by
  have hz₀ : 0≤z := by linarith only [hz]
  have h₁ := mul_nonneg (sub_nonneg.mpr hhi) (show 0≤201*z+100*d by linarith only [hz₀,hd])
  have hHsmall : 80*H≤z := by
    nlinarith only [hHshort,mul_nonneg hs (sub_nonneg.mpr hb'),hsz,hz]
  have hrmin : 98*z≤100*r := by linarith only [ho,hHsmall,hz]
  have h₂ := mul_nonneg (sub_nonneg.mpr hrmin) (show 0≤100*r+98*z by linarith only [hr,hz])
  have h₃ := mul_nonneg (sub_nonneg.mpr hHsmall) (show 0≤80*H+z by linarith only [hH,hz])
  have hm : s*H≤(201/100:ℝ)*z*(B-1)+(63/500:ℝ)*z := by
    nlinarith only [mul_nonneg hs (sub_nonneg.mpr hHshort),mul_nonneg (sub_nonneg.mpr hsq) (sub_nonneg.mpr hb),hsz]
  have h₄ := mul_nonneg hz₀ (sub_nonneg.mpr hm)
  have h₅ := mul_nonneg hs (sub_nonneg.mpr hK)
  have h₆ := mul_nonneg (sub_nonneg.mpr hq) (show 0≤B by linarith only [hb])
  nlinarith only [h₁,h₂,h₃,h₄,h₅,h₆,hd,mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hb'),sq_nonneg z]

theorem finite_small_breadth_credit {z d s r H B K Q : ℝ} (hz : 4000000≤z)
    (hd : 0≤d) (hhi : 100*d≤201*z) (hs : 0≤s) (hsz : 1000*s≤z)
    (hr : 0≤r) (hH : 0≤H) (ho : 1+r+H=z) (hb : 1≤B) (hb' : B≤6)
    (hsq : s^2≤(201/100:ℝ)*z) (hHshort : H≤s*(B-1)+63)
    (hK : K≤z*H) (hq : (197/100:ℝ)*z^2≤Q) :
    d*(d-1)/2+s*K+H^2≤r^2+Q*B := by
  exact finite_small_breadth_credit_of_core_fraction (by linarith only [hz]) hd hhi hs (by linarith only [hsz,hs]) hr hH ho hb hb' hsq hHshort hK hq

/-- The cubic rank deficit pays the whole tail square once the squared rank
gap reaches forty times the rank complement. -/
theorem finite_log_of_rank_square {m d z E : ℝ}
    (hz : 0≤z) (hd : 5*z≤3*d) (hd' : d≤5*z) (hm : d+z=m)
    (hgap : 40*z≤(d-2*z)^2) (hE : E≤z*(d*(d-1)/2)+d*z+z^2) :
    E≤(2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  have h₁ : (2/27:ℝ)*m^3-z*d^2/2=(4*d+z)*(d-2*z)^2/54 := by rw [← hm]; ring
  have hprice : 54*((8/25:ℝ)*m^2+d*z/2+z^2)≤40*z*(4*d+z) := by
    rw [← hm]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hd),
      mul_nonneg hz (sub_nonneg.mpr hd'),sq_nonneg z]
  have hg := mul_nonneg (show 0≤4*d+z by linarith only [hd,hz]) (sub_nonneg.mpr hgap)
  nlinarith only [h₁,hprice,hg,hE]

/-- Outside the one-percent rank band, a rank complement of 900000 suffices
for the squared rank gap. -/
theorem finite_log_off_band {m d z E : ℝ}
    (hz : 900000≤z) (hd : 5*z≤3*d) (hd' : d≤5*z) (hm : d+z=m)
    (hgap : 100*d≤199*z ∨ 201*z≤100*d) (hE : E≤z*(d*(d-1)/2)+d*z+z^2) :
    E≤(2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  have hh : z^2≤10000*(d-2*z)^2 := by
    rcases hgap with h | h
    · nlinarith only [mul_nonneg (show 0≤100*(2*z-d)-z by linarith only [h])
          (show 0≤100*(2*z-d)+z by linarith only [h,hz])]
    · nlinarith only [mul_nonneg (show 0≤100*(d-2*z)-z by linarith only [h])
          (show 0≤100*(d-2*z)+z by linarith only [h,hz])]
  have hz₀ : 0≤z := by linarith only [hz]
  apply finite_log_of_rank_square hz₀ hd hd' hm _ hE
  nlinarith only [hh,mul_nonneg hz₀ (sub_nonneg.mpr hz),hz]

theorem finite_single_excess_off_critical {m d z E : ℝ}
    (hz : 4000000≤z) (hd : 5*z≤3*d) (hd' : d≤5*z) (hm : d+z=m)
    (hgap : 100*d≤199*z ∨ 201*z≤100*d)
    (hE : E≤z*(d*(d-1)/2)+d*z+z^2) :
    E≤(2/27:ℝ)*m^3-(8/25:ℝ)*m^2 :=
  finite_log_off_band (by linarith only [hz]) hd hd' hm hgap hE

end Erdos1160.Higman
