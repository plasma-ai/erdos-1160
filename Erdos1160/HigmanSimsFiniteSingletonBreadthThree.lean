module

public import Erdos1160.HigmanSimsFiniteMixedTailBudget
import Mathlib.Tactic.Linarith

/-! # The mixed-site count at breadth three -/

@[expose] public section

namespace Erdos1160.Higman

/-- At breadth three a singleton third factor leaves at most two core rows and one height bit. -/
theorem finite_singleton_breadth_three_cost {z r s F H T : ℝ} (hz : 8192≤z)
    (hr : 0≤r) (hs : 0≤s) (hF : 0≤F) (hH : 0≤H) (hrH : r+H=z)
    (hshort : H≤2*s+1) (hT : 2*T≤H^2) (hcore : s≤95 ∨ s^2≤2*r+3*s+4)
    (hfan : 3*F≤(s+1)*s*(s-1)) : F*H+s*T≤(271/100:ℝ)*z^2 := by
  have hz₀ : 0≤z := by linarith only [hz]
  have htail := mul_le_mul_of_nonneg_left hT hs
  by_cases hsmall : s≤95
  · have hs₂ := mul_le_mul hsmall hsmall hs (by norm_num : (0:ℝ)≤95)
    have hf : F≤288800 := by
      have hh := mul_le_mul (show s+1≤96 by linarith only [hsmall]) hs₂
        (show 0≤s*s by positivity) (by norm_num : (0:ℝ)≤96)
      nlinarith only [hfan,hh,sq_nonneg s,hs]
    have hh : H≤191 := by linarith only [hsmall,hshort]
    have h₂ : H^2≤191^2 := pow_le_pow_left₀ hH hh 2
    have hbase := mul_nonneg (sub_nonneg.mpr hz) (show 0≤z+8192 by linarith only [hz])
    nlinarith only [htail,hbase,mul_le_mul hh hf hF (by norm_num : (0:ℝ)≤191),
      mul_le_mul hsmall h₂ (sq_nonneg H) (by norm_num : (0:ℝ)≤95)]
  have htri := hcore.resolve_left hsmall
  let t := s+2
  let v := 2*s+1
  let a := (4/3:ℝ)*z^2+4*z*t+(8/3:ℝ)*t^2
  let b := 5*z/3+2*t
  let A (u : ℝ) := a-b*u+u^2/3
  have ht : 0≤t := by dsimp [t]; linarith only [hs]
  have htz : t≤z/62 := finite_mixed_tail_core_fraction hz hs (by linarith only [hrH,hH]) hcore
  have hv : 0≤v := by dsimp [v]; linarith only [hs]
  have hvz : v≤z/16 := by dsimp [v,t] at *; linarith only [htz,hz]
  have hHz : H≤v := hshort
  have hb : b≤2*z := by dsimp [b]; linarith only [htz,hz]
  have ha : (4/3:ℝ)*z^2≤a := by
    dsimp [a]; nlinarith only [mul_nonneg hz₀ ht,sq_nonneg t]
  have hmon : A H*H≤A v*v := by
    have hprod := mul_le_mul hb (show v+H≤z/8 by linarith only [hvz,hHz])
      (show 0≤v+H by linarith only [hv,hH]) (show 0≤2*z by linarith only [hz])
    have hpoly : 0≤a-b*(v+H)+(v^2+v*H+H^2)/3 := by
      nlinarith only [hprod,ha,sq_nonneg z,sq_nonneg v,mul_nonneg hv hH,sq_nonneg H]
    have hdiff := mul_nonneg (sub_nonneg.mpr hHz) hpoly
    dsimp only [A]; nlinarith only [hdiff]
  have hcap : A v≤(1347/1000:ℝ)*z^2 := by
    have hsz : s≤z/62 := by dsimp only [t] at htz; linarith only [htz]
    have hsz' := mul_le_mul_of_nonneg_right hsz hz₀
    have hp := mul_nonneg hz₀ (sub_nonneg.mpr hz)
    dsimp only [A,a,b,v,t]
    nlinarith only [hsz',hsz,hp,hz]
  have hvfrac : v≤(191/95:ℝ)*s := by dsimp only [v]; linarith only [hsmall]
  have horder := finite_mixed_tail_ordered_coefficient hr hs hH hrH.le htri hfan
  change F*s+s^2*H/2≤A H at horder
  have hcharge : (F*H+s*T)*s≤A H*H := by
    nlinarith only [mul_le_mul_of_nonneg_right horder hH,mul_le_mul_of_nonneg_left htail hs]
  have hbound := mul_le_mul hcap hvfrac hv
    (show 0≤(1347/1000:ℝ)*z^2 by positivity)
  apply le_of_mul_le_mul_right (a := s) _ (show 0<s by linarith only [hsmall])
  nlinarith only [hcharge,hmon,hbound,mul_nonneg (sq_nonneg z) hs]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finite_singleton_breadth_three_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finite_singleton_breadth_three_cost
