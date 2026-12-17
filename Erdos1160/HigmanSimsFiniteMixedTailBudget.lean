module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! # Ordered mixed sites with a smaller rank complement -/

@[expose] public section

namespace Erdos1160.Higman

/-- The triangular bound controls the core using the actual second rank. -/
theorem finite_mixed_tail_core_fraction {z r s : ℝ} (hz : 8192≤z) (hs : 0≤s) (hrz : r≤z)
    (hcore : s≤95 ∨ s^2≤2*r+3*s+4) : s+2≤z/62 := by
  rcases hcore with hsmall | htri
  · linarith only [hsmall,hz]
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0<s+2+z/62-7 by linarith only [hz,hs])
  have hz' := mul_nonneg (show 0≤z by linarith only [hz]) (show 0≤z-8122 by linarith only [hz])
  nlinarith only [hp,hz',htri,hrz]

/-- Retain the dependence of the mixed-site coefficient on the tail height. -/
theorem finite_mixed_tail_ordered_coefficient {z r s F H : ℝ} (hr : 0≤r) (hs : 0≤s)
    (hH : 0≤H) (hrH : r+H≤z) (htri : s^2≤2*r+3*s+4)
    (hfan : 3*F≤(s+1)*s*(s-1)) :
    let t := s+2
    F*s+s^2*H/2 ≤ (4/3:ℝ)*z^2+4*z*t+(8/3:ℝ)*t^2-(5*z/3+2*t)*H+H^2/3 := by
  intro t
  have ht : 0≤t := by dsimp only [t]; linarith only [hs]
  have h₁ : s*(s+1)≤2*(r+2*t) := by dsimp only [t]; nlinarith only [htri]
  have h₂ : s*(s-1)≤2*(r+t) := by dsimp only [t]; nlinarith only [htri]
  have h₃ : 3*F≤2*(s+1)*(r+t) := by
    nlinarith only [hfan,mul_le_mul_of_nonneg_left h₂ (show 0≤s+1 by linarith only [hs])]
  have hf : F*s≤(4/3:ℝ)*(r+2*t)*(r+t) := by
    nlinarith only [mul_le_mul_of_nonneg_right h₃ hs,
      mul_le_mul_of_nonneg_right h₁ (show 0≤r+t by linarith only [hr,ht])]
  have hheight := mul_le_mul_of_nonneg_right (show s^2≤2*(r+2*t) by nlinarith only [h₁,hs]) hH
  have hgap := mul_nonneg (show 0≤z-H-r by linarith only [hrH])
    (show 0≤(4/3:ℝ)*(z-H+r)+4*t+H by linarith only [hrH,hr,ht,hH])
  nlinarith only [hf,hheight,hgap]

/-- The ordered mixed digits and the tail square fit the same breadth charge. -/
theorem finite_mixed_tail_charge {z r s F H T B : ℝ}
    (hz : 8192≤z) (hr : 0≤r) (hs : 0≤s) (hF : 0≤F) (hH : 0≤H) (hB : 0≤B)
    (hrH : r+H≤z) (hHB : H≤s*B) (hT : 2*T≤H^2)
    (hcore : s≤95 ∨ s^2≤2*r+3*s+4) (hfan : 3*F≤(s+1)*s*(s-1)) :
    F*H+s*T+H^2≤(1401/1000:ℝ)*z^2*B := by
  have hz₀ : 0≤z := by linarith only [hz]
  have hHz : H≤z := by linarith only [hrH,hr]
  have hcharge : F*H+s*T≤(F*s+s^2*H/2)*B := by
    have hf := mul_le_mul_of_nonneg_left hHB hF
    have ht := mul_le_mul_of_nonneg_left hT hs
    have hh := mul_le_mul_of_nonneg_right hHB (mul_nonneg hs hH)
    nlinarith only [hf,ht,hh]
  rcases hcore with hsmall | htri
  · have hs₂ := mul_le_mul hsmall hsmall hs (by norm_num : (0:ℝ)≤95)
    have hFsmall : F≤288800 := by
      have hh := mul_le_mul (show s+1≤96 by linarith only [hsmall]) hs₂
        (show 0≤s*s by positivity) (by norm_num : (0:ℝ)≤96)
      nlinarith only [hfan,hh,sq_nonneg s,hs]
    have hcoef : F*s+s^2*H/2+s*z≤z^2 := by
      have hf := mul_le_mul hFsmall hsmall hs (by norm_num : (0:ℝ)≤288800)
      have hh := mul_le_mul hs₂ hHz hH (by norm_num : (0:ℝ)≤95*95)
      have hsz := mul_le_mul_of_nonneg_right hsmall hz₀
      have hbase := mul_nonneg (show 0≤z-8192 by linarith only [hz])
        (show 0≤z+8192-(9215/2:ℝ) by linarith only [hz])
      nlinarith only [hf,hh,hsz,hbase]
    have hp := mul_le_mul_of_nonneg_right hcoef hB
    have ht : H^2≤s*z*B := by
      nlinarith only [mul_le_mul_of_nonneg_left hHz hH,mul_le_mul_of_nonneg_left hHB hz₀]
    nlinarith only [hcharge,hp,ht,mul_nonneg (sq_nonneg z) hB]
  · let t := s+2
    have ht : 0≤t := by dsimp only [t]; linarith only [hs]
    have htfrac : t≤z/62 := finite_mixed_tail_core_fraction hz hs (by linarith only [hrH,hH]) (Or.inr htri)
    have horder := finite_mixed_tail_ordered_coefficient hr hs hH hrH htri hfan
    change F*s+s^2*H/2≤(4/3:ℝ)*z^2+4*z*t+(8/3:ℝ)*t^2-(5*z/3+2*t)*H+H^2/3 at horder
    have hcoef : F*s+s^2*H/2≤(1401/1000:ℝ)*z^2-4*z*H/3 := by
      have hzt := mul_le_mul_of_nonneg_right htfrac hz₀
      have ht₂ := mul_le_mul htfrac htfrac ht (by linarith only [hz₀] : 0≤z/62)
      nlinarith only [horder,hzt,ht₂,mul_nonneg ht hH,
        mul_nonneg hH (sub_nonneg.mpr hHz),sq_nonneg z]
    have hsafe : H≤z*B := hHB.trans (mul_le_mul_of_nonneg_right
      (show s≤z by dsimp only [t] at htfrac; linarith only [htfrac,hz₀]) hB)
    have htail := mul_le_mul_of_nonneg_right hsafe hH
    nlinarith only [hcharge,mul_le_mul_of_nonneg_right hcoef hB,htail,
      mul_nonneg (mul_nonneg hz₀ hH) hB]

/-- The charge fits the outside pairs throughout the upper rank range. -/
theorem finite_mixed_tail_outside_pairs {z d s : ℝ} (hz : 8192≤z) (hlo : 17*z≤10*d)
    (hs : s+2≤z/62) : (141/100:ℝ)*z^2≤(d-s)*(d-s-1)/2 := by
  have h₁ : (42/25:ℝ)*z≤d-s-1 := by linarith only [hz,hlo,hs]
  have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (show 0≤d-s-1+(42/25:ℝ)*z by linarith only [h₁,hz])
  nlinarith only [h₂,h₁,hz,sq_nonneg z]

end Erdos1160.Higman
