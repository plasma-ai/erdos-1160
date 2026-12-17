module

public import Erdos1160.HigmanSimsFiniteThirdRankBudget
import Erdos1160.HigmanSimsFiniteMixedTailBudget
import Mathlib.Tactic.Linarith

/-! # A singleton third factor with at least three breadth dimensions -/

@[expose] public section

namespace Erdos1160.Higman

/-- In the one-percent rank interval the minimum outside-pair allowance is
393/200 of the squared rank complement per breadth dimension. -/
theorem finite_singleton_outside_pairs {d s z : ℝ} (hz : 65536≤z) (hs : 140*s≤z)
    (hd : 199*z≤100*d) : (393/200:ℝ)*z^2≤(d-s)*(d-s-1)/2 := by
  have hh : (19825/10000:ℝ)*z≤d-s-1 := by linarith only [hs,hd,hz]
  have hp := mul_nonneg (sub_nonneg.mpr hh)
    (show 0≤d-s-1+(19825/10000)*z by linarith only [hh,hz])
  nlinarith only [hp,hh,hz,sq_nonneg z]

/-- A singleton third factor recovers its first breadth credit up to one
height bit. At breadth three this pays for two first-table rows. -/
theorem finite_singleton_middle_credit_of_pair_bound {z d s r H B C Q : ℝ} (hz : 65536≤z)
    (hs : 0≤s) (hsz : 140*s≤z)
    (hr : 0≤r) (hH : 0≤H) (ho : r+H=z) (hb : B=3 ∨ 4≤B) (hb' : B≤9)
    (hshort : H≤s*(B-1)+1) (hq : (193/100:ℝ)*z^2≤Q)
    (hcredit : d*(d-1)+(37/20:ℝ)*z^2≤3*Q)
    (hC : C≤(7/5:ℝ)*z^2*(B-1+1/96)) :
    d*(d-1)+C+H^2≤r^2+Q*B := by
  have hz₀ : 0≤z := by linarith only [hz]
  rcases hb with h | h
  · subst B
    have hH' : 200*H≤3*z := by linarith only [hshort,hsz,hz]
    have hr' : 197*z≤200*r := by linarith only [ho,hH']
    have hm := mul_nonneg (sub_nonneg.mpr hH') (show 0≤3*z+200*H by linarith only [hz₀,hH])
    have hn := mul_nonneg (sub_nonneg.mpr hr') (show 0≤197*z+200*r by linarith only [hz₀,hr])
    nlinarith only [hm,hn,hcredit,hC,sq_nonneg z]
  · have hH' : 17*H≤z := by
      nlinarith only [hshort,mul_nonneg hs (sub_nonneg.mpr hb'),hsz,hz]
    have hr' : 94*z≤100*r := by linarith only [ho,hH',hz]
    have hm := mul_nonneg (sub_nonneg.mpr hH') (show 0≤z+17*H by linarith only [hz₀,hH])
    have hn := mul_nonneg (sub_nonneg.mpr hr') (show 0≤94*z+100*r by linarith only [hz₀,hr])
    have hQB := mul_nonneg (sub_nonneg.mpr hq) (show 0≤B-3 by linarith only [h])
    nlinarith only [hm,hn,hQB,hcredit,hC,
      mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h),sq_nonneg z]

/-- The one-percent interval supplies both pair allowance bounds. -/
theorem finite_singleton_middle_credit {z d s r H B C Q : ℝ} (hz : 65536≤z)
    (hd : 0≤d) (hhi : 100*d≤201*z) (hs : 0≤s) (hsz : 140*s≤z)
    (hr : 0≤r) (hH : 0≤H) (ho : r+H=z) (hb : B=3 ∨ 4≤B) (hb' : B≤9)
    (hshort : H≤s*(B-1)+1) (hq : (393/200:ℝ)*z^2≤Q)
    (hC : C≤(7/5:ℝ)*z^2*(B-1+1/96)) :
    d*(d-1)+C+H^2≤r^2+Q*B := by
  have hd₂ := mul_nonneg (sub_nonneg.mpr hhi) (show 0≤201*z+100*d by linarith only [hz,hd])
  exact finite_singleton_middle_credit_of_pair_bound hz hs hsz hr hH ho hb hb' hshort
    (by nlinarith only [hq,sq_nonneg z]) (by nlinarith only [hd₂,hd,hq,sq_nonneg z]) hC

/-- Keep the first two rows correlated with their outside pairs in the smaller complement range. -/
theorem finite_singleton_small_complement_pairs {z d s : ℝ} (hz : 8192≤z) (hs : 0≤s)
    (hsz : s+2≤z/62) (hlo : 389*z≤200*d) (hhi : 200*d≤411*z) :
    let Q := (d-s)*(d-s-1)/2
    (37/20:ℝ)*z^2≤Q ∧ d*(d-1)+(179/100:ℝ)*z^2≤3*Q := by
  intro Q
  have hz₀ : 0≤z := by linarith only [hz]
  have hd₀ : 0≤d := by linarith only [hlo,hz₀]
  have hpair : (1927/1000:ℝ)*z≤d-s-1 := by linarith only [hlo,hsz,hz]
  constructor
  · change (37/20:ℝ)*z^2≤(d-s)*(d-s-1)/2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hpair)
      (show 0≤d-s-1+(1927/1000:ℝ)*z by linarith only [hpair,hz₀]),show 0≤d-s-1 by linarith only [hpair,hz₀],sq_nonneg z]
  · change d*(d-1)+(179/100:ℝ)*z^2≤3*((d-s)*(d-s-1)/2)
    have hd₂ := mul_nonneg (sub_nonneg.mpr hlo) (show 0≤200*d+389*z by linarith only [hd₀,hz₀])
    have hds := mul_le_mul (show d≤(411/200:ℝ)*z by linarith only [hhi])
      (show s≤z/62 by linarith only [hsz]) hs (by positivity : 0≤(411/200:ℝ)*z)
    nlinarith only [hd₂,hds,hhi,mul_nonneg hz₀ (sub_nonneg.mpr hz),hs,sq_nonneg s]

/-- The short singleton tail spends only the breadth after the first unit, plus one height bit. -/
theorem finite_singleton_short_tail_charge {z r s F H T B : ℝ}
    (hz : 8192≤z) (hr : 0≤r) (hs : 0≤s) (hF : 0≤F) (hH : 0≤H) (hB : 3≤B)
    (hrH : r+H≤z) (hshort : H≤s*(B-1)+1) (hT : 2*T≤H^2)
    (hcore : s≤95 ∨ s^2≤2*r+3*s+4) (hfan : 3*F≤(s+1)*s*(s-1)) :
    F*H+s*T+H^2≤(1401/1000:ℝ)*z^2*(B-1+1/95) := by
  have hz₀ : 0≤z := by linarith only [hz]
  by_cases hsmall : s≤95
  · have hs₂ := mul_le_mul hsmall hsmall hs (by norm_num : (0:ℝ)≤95)
    have hFs : F≤288800 := by
      have hh := mul_le_mul (show s+1≤96 by linarith only [hsmall]) hs₂
        (mul_nonneg hs hs) (by norm_num : (0:ℝ)≤96)
      nlinarith only [hfan,hh,sq_nonneg s,hs]
    let A := F+s*H/2+z
    have hHz : H≤z := by linarith only [hrH,hr]
    have hA : 0≤A := by dsimp only [A]; positivity
    have hcoef : A*s≤z^2 := by
      dsimp only [A]
      have hf := mul_le_mul hFs hsmall hs (by norm_num : (0:ℝ)≤288800)
      have hh := mul_le_mul hs₂ hHz hH (by norm_num : (0:ℝ)≤95*95)
      have hsz := mul_le_mul_of_nonneg_right hsmall hz₀
      have hbase := mul_nonneg (sub_nonneg.mpr hz)
        (show 0≤z+8192-(9215/2:ℝ) by linarith only [hz])
      nlinarith only [hf,hh,hsz,hbase]
    have hconst : A≤z^2/80 := by
      dsimp only [A]
      have hh := mul_le_mul hsmall hHz hH (by norm_num : (0:ℝ)≤95)
      have hbase := mul_nonneg (sub_nonneg.mpr hz) (show 0≤z+8192-3880 by linarith only [hz])
      nlinarith only [hFs,hh,hbase]
    have hcost : F*H+s*T+H^2≤A*H := by
      dsimp only [A]
      nlinarith only [mul_le_mul_of_nonneg_left hT hs,mul_le_mul_of_nonneg_left hHz hH]
    have hB₁ : 0≤B-1 := by linarith only [hB]
    nlinarith only [hcost,mul_le_mul_of_nonneg_left hshort hA,
      mul_le_mul_of_nonneg_right hcoef hB₁,hconst,mul_nonneg (sq_nonneg z) hB₁,sq_nonneg z]
  · have hHB : H≤s*(B-1+1/95) := by nlinarith only [hshort,lt_of_not_ge hsmall]
    exact finite_mixed_tail_charge hz hr hs hF hH (by linarith only [hB]) hrH hHB hT hcore hfan

/-- The singleton third factor pays both first rows at complement 8192. -/
theorem finite_singleton_small_complement_credit {z d s r H B C Q : ℝ} (hz : 8192≤z)
    (hd : 0≤d) (hhi : 200*d≤411*z) (hs : 0≤s) (hsz : s+2≤z/62)
    (hr : 0≤r) (hH : 0≤H) (ho : r+H=z) (hb : B=3 ∨ 4≤B)
    (hshort : H≤s*(B-1)+1) (hq : (37/20:ℝ)*z^2≤Q)
    (hcredit : d*(d-1)+(179/100:ℝ)*z^2≤3*Q)
    (hbulk : C+H^2≤(1401/1000:ℝ)*z^2*B)
    (hc : C+H^2≤(1401/1000:ℝ)*z^2*(B-1+1/95))
    (hthree : B=3 → C≤(271/100:ℝ)*z^2) : d*(d-1)+C+H^2≤r^2+Q*B := by
  have hz₀ : 0≤z := by linarith only [hz]
  by_cases hlarge : 10≤B
  · have hd₂ := mul_nonneg (sub_nonneg.mpr hhi) (show 0≤411*z+200*d by linarith only [hz₀,hd])
    nlinarith only [hd₂,hd,hbulk,mul_le_mul_of_nonneg_right hq (by linarith only [hlarge] : 0≤B),
      mul_nonneg (sub_nonneg.mpr hlarge) (sq_nonneg z),sq_nonneg r,sq_nonneg z]
  · rcases hb with h | h
    · subst B
      have hH' : 30*H≤z := by linarith only [hshort,hsz,hz₀]
      have hr' : 29*z≤30*r := by linarith only [ho,hH']
      have hH₂ := mul_nonneg (sub_nonneg.mpr hH') (show 0≤z+30*H by linarith only [hz₀,hH])
      have hr₂ := mul_nonneg (sub_nonneg.mpr hr') (show 0≤30*r+29*z by linarith only [hr,hz₀])
      nlinarith only [hcredit,hthree rfl,hH₂,hr₂,sq_nonneg z]
    · have hH' : 6*H≤z := by
        nlinarith only [hshort,hsz,hs,mul_nonneg hs (show 0≤10-B by linarith only [hlarge])]
      have hr' : 5*z≤6*r := by linarith only [ho,hH']
      have hr₂ := mul_nonneg (sub_nonneg.mpr hr') (show 0≤6*r+5*z by linarith only [hr,hz₀])
      have hQB := mul_le_mul_of_nonneg_right hq (show 0≤B-3 by linarith only [h])
      nlinarith only [hcredit,hc,hr₂,hQB,mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h),sq_nonneg z]

end Erdos1160.Higman
