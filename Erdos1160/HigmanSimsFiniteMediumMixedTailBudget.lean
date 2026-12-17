module

public import Erdos1160.HigmanSimsFiniteMixedTailBudget
import Mathlib.Tactic.Linarith

/-! # Mixed-tail credits at rank complement 6144 -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The triangular core is at most a fifty-third of the complement, including two extra positions. -/
theorem finite_mixed_tail_core_fraction_from_6144 {z r s : ℝ} (hz : 6144≤z) (hs : 0≤s) (hrz : r≤z)
    (hcore : s≤95 ∨ s^2≤2*r+3*s+4) : s+2≤z/53 := by
  rcases hcore with hsmall | htri
  · linarith only [hsmall,hz]
  by_contra! h
  have hp := mul_pos (sub_pos.mpr h) (show 0<s+2+z/53-7 by linarith only [hz,hs])
  have hz' := mul_nonneg (show 0≤z by linarith only [hz]) (show 0≤z-5989 by linarith only [hz])
  nlinarith only [hp,hz',htri,hrz]

/-- Combining the small-core fan and row bounds pays the mixed tail and tail square. -/
theorem finite_mixed_tail_charge_from_6144 {z r s F H T B : ℝ}
    (hz : 6144≤z) (hr : 0≤r) (hs : 0≤s) (hF : 0≤F) (hH : 0≤H) (hB : 0≤B)
    (hrH : r+H≤z) (hHB : H≤s*B) (hT : 2*T≤H^2) (hFsr : F≤s*r)
    (hcore : s≤95 ∨ s^2≤2*r+3*s+4) (hfan : 3*F≤(s+1)*s*(s-1)) :
    F*H+s*T+H^2≤(141/100:ℝ)*z^2*B := by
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
    have hrows : F+s*H≤s*z := by nlinarith only [hFsr,mul_le_mul_of_nonneg_left hrH hs]
    have hcoef : F*s+s^2*H/2+s*H≤(141/100:ℝ)*z^2 := by
      have hf := mul_le_mul (show s/2-1≤93/2 by linarith only [hsmall]) hFsmall hF
        (by norm_num : (0:ℝ)≤93/2)
      have hh := mul_le_mul_of_nonneg_left hrows (show 0≤s/2+1 by linarith only [hs])
      have hsz := mul_le_mul_of_nonneg_right (show s^2/2+s≤9215/2 by nlinarith only [hs₂,hsmall]) hz₀
      have hbase := mul_nonneg (show 0≤z-6144 by linarith only [hz])
        (show 0≤(141/100:ℝ)*(z+6144)-9215/2 by linarith only [hz])
      nlinarith only [hf,hh,hsz,hbase]
    have ht := mul_le_mul_of_nonneg_right hHB hH
    nlinarith only [hcharge,ht,mul_le_mul_of_nonneg_right hcoef hB]
  · let t := s+2
    have ht : 0≤t := by dsimp only [t]; linarith only [hs]
    have htfrac : t≤z/53 := finite_mixed_tail_core_fraction_from_6144 hz hs
      (by linarith only [hrH,hH]) (Or.inr htri)
    have horder := finite_mixed_tail_ordered_coefficient hr hs hH hrH htri hfan
    change F*s+s^2*H/2≤(4/3:ℝ)*z^2+4*z*t+(8/3:ℝ)*t^2-(5*z/3+2*t)*H+H^2/3 at horder
    have hcoef : F*s+s^2*H/2≤(141/100:ℝ)*z^2-4*z*H/3 := by
      have hzt := mul_le_mul_of_nonneg_right htfrac hz₀
      have ht₂ := mul_le_mul htfrac htfrac ht (by linarith only [hz₀] : 0≤z/53)
      nlinarith only [horder,hzt,ht₂,mul_nonneg ht hH,
        mul_nonneg hH (sub_nonneg.mpr hHz),sq_nonneg z]
    have hsafe : H≤z*B := hHB.trans (mul_le_mul_of_nonneg_right
      (show s≤z by dsimp only [t] at htfrac; linarith only [htfrac,hz₀]) hB)
    have htail := mul_le_mul_of_nonneg_right hsafe hH
    nlinarith only [hcharge,mul_le_mul_of_nonneg_right hcoef hB,htail,
      mul_nonneg (mul_nonneg hz₀ hH) hB]

/-- The ordered tail charge fits the outside pairs at the smaller cutoff. -/
theorem finite_mixed_tail_outside_pairs_from_6144 {z d s : ℝ} (hz : 6144≤z) (hlo : 17*z≤10*d)
    (hs : s+2≤z/53) : (141/100:ℝ)*z^2≤(d-s)*(d-s-1)/2 := by
  have h₁ : (42/25:ℝ)*z≤d-s-1 := by linarith only [hz,hlo,hs]
  have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (show 0≤d-s-1+(42/25:ℝ)*z by linarith only [h₁,hz])
  nlinarith only [h₂,h₁,hz,sq_nonneg z]

end Erdos1160.Higman
