module

public import Erdos1160.HigmanSimsFiniteMixedTailBudget
import Mathlib.Tactic.Linarith

/-! # Third-factor credits at smaller rank complements -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Outside pairs contribute more than the mixed charge at every rank in the finite band. -/
theorem finite_small_third_outside_pairs {z d s : ℝ} (hz : 8192≤z) (hlo : 193*z≤100*d)
    (hs : s+2≤z/62) : (183/100:ℝ)*z^2≤(d-s)*(d-s-1)/2 := by
  have h₁ : (3827/2000:ℝ)*z≤d-s-1 := by linarith only [hz,hlo,hs]
  have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (show 0≤d-s-1+(3827/2000:ℝ)*z by linarith only [h₁,hz])
  nlinarith only [h₂,h₁,hz,sq_nonneg z]

/-- Ten breadth units pay both first-table rows after the tail square. -/
theorem finite_small_third_high_credit {z d B C Q : ℝ} (hz : 0≤z) (hd : 0≤d)
    (hhi : 100*d≤207*z) (hb : 10≤B) (hq : (183/100:ℝ)*z^2≤Q)
    (hcost : C≤(1401/1000:ℝ)*z^2*B) : d*(d-1)+C≤Q*B := by
  have hd₂ := mul_nonneg (sub_nonneg.mpr hhi) (show 0≤207*z+100*d by linarith only [hz,hd])
  nlinarith only [hd₂,hd,hcost,mul_nonneg (sub_nonneg.mpr hq) (show 0≤B by linarith only [hb]),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg z),sq_nonneg z]

/-- A small breadth leaves a short tail. The third-factor charge retains the
actual outside-pair count for the first one or two rows. -/
theorem finite_small_third_low_credit {z d s r F H T B j : ℝ} (hj : j=1 ∨ j=2)
    (hz : 8192≤z) (hhi : 100*d≤207*z) (hs : 0≤s) (hsz : s+2≤z/62)
    (hr : 0≤r) (hF : 0≤F) (hH : 0≤H) (ho : 2-j+r+H=z) (hb : j≤B) (hb' : B≤9)
    (hcore : s≤95 ∨ (96≤s ∧ s^2≤2*r+3*s+4)) (hfan : 3*F≤(s+1)*s*(s-1))
    (hshort : H≤s*(B-j)+36) (hT : 2*T≤H^2)
    (hq : (183/100:ℝ)*z^2≤(d-s)*(d-s-1)/2) :
    j*(d*(d-1)/2)+F*H+s*T+H^2≤r^2+(d-s)*(d-s-1)/2*B := by
  let Q := (d-s)*(d-s-1)/2
  let R := F+s*H/2
  have hz₀ : 0≤z := by linarith only [hz]
  have hj₀ : 1≤j := by rcases hj with h | h <;> linarith only [h]
  have hj₁ : j≤2 := by rcases hj with h | h <;> linarith only [h]
  have hrH : r+H≤z := by linarith only [ho,hj₁]
  have hHz : H≤z := by linarith only [hrH,hr]
  have hR₀ : 0≤R := by dsimp only [R]; positivity
  have hHs : H≤(7/50:ℝ)*z := by
    have hh := mul_le_mul_of_nonneg_left (show B-j≤8 by linarith only [hb',hj₀]) hs
    nlinarith only [hh,hshort,hsz,hz]
  have hrs : (17/20:ℝ)*z≤r := by linarith only [ho,hHs,hj₀,hz]
  have htail := mul_le_mul hHs hHs hH (by positivity : 0≤(7/50:ℝ)*z)
  have hr₂ := mul_le_mul hrs hrs (by positivity : 0≤(17/20:ℝ)*z) hr
  have hcost : F*H+s*T≤H*R := by
    dsimp only [R]
    nlinarith only [mul_le_mul_of_nonneg_left hT hs]
  have hC : F*H+s*T+H^2≤((1401/1000:ℝ)*(B-j)+11/20)*z^2 := by
    rcases hcore with hsmall | htri
    · have hs₂ := mul_le_mul hsmall hsmall hs (by norm_num : (0:ℝ)≤95)
      have hFsmall : F≤288800 := by
        have hh := mul_le_mul (show s+1≤96 by linarith only [hsmall]) hs₂
          (show 0≤s*s by positivity) (by norm_num : (0:ℝ)≤96)
        nlinarith only [hfan,hh,sq_nonneg s,hs]
      have hcoef : s*R≤z^2 := by
        dsimp only [R]
        have hf := mul_le_mul hFsmall hsmall hs (by norm_num : (0:ℝ)≤288800)
        have hh := mul_le_mul hs₂ hHz hH (by norm_num : (0:ℝ)≤95*95)
        have hbase := mul_nonneg (show 0≤z-8192 by linarith only [hz])
          (show 0≤z+8192-(9025/2:ℝ) by linarith only [hz])
        nlinarith only [hf,hh,hbase]
      have hconst : 36*R≤(2/5:ℝ)*z^2 := by
        dsimp only [R]
        have hh := mul_le_mul hsmall hHz hH (by norm_num : (0:ℝ)≤95)
        have hbase := mul_nonneg (show 0≤z-8192 by linarith only [hz])
          (show 0≤(2/5:ℝ)*(z+8192)-1710 by linarith only [hz])
        nlinarith only [hFsmall,hh,hbase]
      nlinarith only [hcost,htail,mul_le_mul_of_nonneg_right hshort hR₀,hconst,
        mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hb),
        mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg z),sq_nonneg z]
    · obtain ⟨hs₉₆,htri⟩ := htri
      let t := s+2
      have hcoef : s*R≤(1401/1000:ℝ)*z^2 := by
        have ht : 0≤t := by dsimp only [t]; linarith only [hs]
        have htfrac : t≤z/62 := hsz
        have horder := finite_mixed_tail_ordered_coefficient hr hs hH hrH htri hfan
        change F*s+s^2*H/2≤(4/3:ℝ)*z^2+4*z*t+(8/3:ℝ)*t^2-(5*z/3+2*t)*H+H^2/3 at horder
        dsimp only [R]
        nlinarith only [horder,mul_le_mul_of_nonneg_right htfrac hz₀,
          mul_le_mul htfrac htfrac ht (by linarith only [hz₀] : 0≤z/62),
          mul_nonneg ht hH,mul_nonneg hH (sub_nonneg.mpr hHz),mul_nonneg hz₀ hH,sq_nonneg z]
      have hcharge : H≤s*(B-j+3/8) := by nlinarith only [hshort,hs₉₆]
      nlinarith only [hcost,htail,mul_le_mul_of_nonneg_right hcharge hR₀,
        mul_le_mul_of_nonneg_right hcoef (show 0≤B-j+3/8 by linarith only [hb]),sq_nonneg z]
  have hrow : d*(d-1)/2≤Q+(17/500:ℝ)*z^2 := by
    have hdS := mul_le_mul (show d≤207*z/100 by linarith only [hhi])
      (show s≤z/62 by linarith only [hsz]) hs (by positivity : 0≤207*z/100)
    dsimp only [Q]
    nlinarith only [hdS,hs,sq_nonneg s,sq_nonneg z]
  change j*(d*(d-1)/2)+F*H+s*T+H^2≤r^2+Q*B
  change (183/100:ℝ)*z^2≤Q at hq
  nlinarith only [hC,hr₂,mul_le_mul_of_nonneg_right hrow (show 0≤j by linarith only [hj₀]),
    mul_le_mul_of_nonneg_right hj₁ (sq_nonneg z),mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr hb),
    mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg z),sq_nonneg z]

end Erdos1160.Higman
