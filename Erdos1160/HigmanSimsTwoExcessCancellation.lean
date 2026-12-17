module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Cancellation between mixed pairs and occupied breadth -/

@[expose] public section

namespace Erdos1160.Higman

/-- The breadth credits pay the mixed cost, apart from a quadratic correction
on the lower side of the critical rank. The triangular bound is needed only
for cores of size at least 96. -/
theorem breadth_pays_mixed_cost {z d s r H B K u : ℝ}
    (hz : 30000 ≤ z) (hd : 5*z ≤ 3*d) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hRH : r+H ≤ z) (hHB : H ≤ s*B)
    (hK : K ≤ z*H) (hcore : s^2 ≤ 3*z)
    (htri : 95 ≥ s ∨ (96 ≤ s ∧ s^2 ≤ 2*r+3*s+4))
    (hu : 0 ≤ u) (hdu : 2*z-u ≤ d) (hu' : 3*u ≤ z) :
    s*K+H^2 ≤ (d-s)*(d-s-1)/2*B+r^2+z*u^2/48 := by
  let Q := (d-s)*(d-s-1)/2
  change s*K+H^2 ≤ Q*B+r^2+z*u^2/48
  have hz₀ : 0 ≤ z := by linarith only [hz]
  have hsz : 100*s ≤ z := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn) (show 0 < 100*s+z by linarith only [hs,hz])
    nlinarith only [hp,hcore,mul_nonneg hz₀ (sub_nonneg.mpr hz)]
  have hsmallQ : 32*z^2/25 ≤ Q := by
    have ht : 8*z/5 ≤ d-s-1 := by linarith only [hd,hsz,hz]
    have hp := mul_nonneg (sub_nonneg.mpr ht)
      (show 0 ≤ d-s-1+8*z/5 by linarith only [ht,hz])
    dsimp only [Q]
    nlinarith only [hp,ht,hz]
  have hQ : 0 ≤ Q := by nlinarith only [hsmallQ,sq_nonneg z]
  have hpos : 0 ≤ z*u^2 := mul_nonneg hz₀ (sq_nonneg _)
  by_cases hs₀ : s=0
  · subst s
    have hzero : H=0 := by linarith only [hHB,hH]
    rw [hzero]
    nlinarith only [mul_nonneg hQ hB,sq_nonneg r,hpos]
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs₀)
  have hbase : s*(s*K+H^2-Q*B) ≤ H*(s^2*z+s*H-Q) := by
    have hp := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hK)
    have hq := mul_nonneg hQ (sub_nonneg.mpr hHB)
    nlinarith only [hp,hq]
  by_cases hsmall : s≤95 ∨ 2*r≤z
  · have hss : s^2 ≤ z+3*s+4 := by
      rcases htri with ht | ⟨_,ht⟩
      · nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (show 0≤95+s by linarith only [hs]),hz,hs]
      · rcases hsmall with hh | hh
        · nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (show 0≤95+s by linarith only [hs]),hz,hs]
        · linarith only [hh,ht]
    have hpaid : s^2*z+s*H ≤ Q := by
      have h₁ := mul_nonneg hz₀ (sub_nonneg.mpr hss)
      have h₂ := mul_nonneg hs (show 0≤z-H by linarith only [hRH,hr])
      have h₃ := mul_nonneg hz₀ (sub_nonneg.mpr hsz)
      have h₄ := mul_nonneg hz₀ (sub_nonneg.mpr hz)
      nlinarith only [h₁,h₂,h₃,h₄,hsmallQ]
    have ht := mul_nonpos_of_nonneg_of_nonpos hH (sub_nonpos.mpr hpaid)
    have hc : s*K+H^2-Q*B ≤ 0 := by
      by_contra! h
      exact (not_lt_of_ge (hbase.trans ht)) (mul_pos hspos h)
    nlinarith only [hc,sq_nonneg r,hpos]
  have hs96 : 96 ≤ s := (htri.resolve_left (fun h => hsmall (Or.inl h))).1
  have hst := (htri.resolve_left (fun h => hsmall (Or.inl h))).2
  have hrz : z ≤ 2*r := le_of_lt (lt_of_not_ge (fun h => hsmall (Or.inr h)))
  have hQ' : 2*z^2-2*z*(s+u)-z ≤ Q := by
    have hv : 1≤2*z-u-s := by linarith only [hz,hu',hsz]
    have hp := mul_nonneg (show 0≤d-(2*z-u) by linarith only [hdu])
      (show 0≤(d-s)+(2*z-u-s)-1 by linarith only [hdu,hv])
    dsimp only [Q]
    nlinarith only [hp,sq_nonneg (s+u),hs,hu]
  have hdim : s^2*z+s*H-Q ≤ z*(5*s+5+2*u-H) := by
    have hp := mul_nonneg hz₀ (sub_nonneg.mpr hst)
    have hq := mul_nonneg hz₀ (sub_nonneg.mpr hRH)
    have ht := mul_nonneg hH (show 0≤z-s by linarith only [hsz,hs])
    nlinarith only [hp,hq,ht,hQ']
  have hfront : s*(s*K+H^2-Q*B) ≤ z*(13*s^2+2*u^2) := by
    have h₁ := mul_nonneg hH (sub_nonneg.mpr hdim)
    have h₂ := sq_nonneg (2*H-(5*s+5+2*u))
    have h₃ := sq_nonneg (5*s+5-2*u)
    have h₄ := mul_nonneg (sub_nonneg.mpr hs96) (show 0≤s+46 by linarith only [hs])
    have h₅ : H*(5*s+5+2*u-H) ≤ 13*s^2+2*u^2 := by
      nlinarith only [h₂,h₃,h₄]
    nlinarith only [hbase,h₁,mul_nonneg hz₀ (sub_nonneg.mpr h₅)]
  have hpivot : 13*z*s ≤ r^2 := by
    have h₁ := mul_nonneg hz₀ (sub_nonneg.mpr hsz)
    have h₂ := mul_nonneg (sub_nonneg.mpr hrz) (show 0≤2*r+z by linarith only [hr,hz])
    nlinarith only [h₁,h₂,sq_nonneg z]
  have hcost := mul_nonneg hs (sub_nonneg.mpr hpivot)
  have hgap := mul_nonneg (sub_nonneg.mpr hs96) hpos
  by_contra! h
  have hbad := mul_pos hspos (sub_pos.mpr h)
  nlinarith only [hbad,hfront,hcost,hgap]

/-- Two excess first-layer bits suffice for the logarithmic profile budget
at any ordinary third height. The inputs are the exact raw chart ledger
and its two dimension bounds. -/
theorem two_excess_breadth_log_budget {m d z s r H B K x E : ℝ}
    (hm : 256 ≤ m) (hm' : d+z=m) (hz : 30000 ≤ z) (hd : 5*z ≤ 3*d)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hRH : r+H ≤ z) (hHB : H ≤ s*B) (hK : K ≤ z*H)
    (hcore : s^2 ≤ 3*z) (htri : s≤95 ∨ (96≤s ∧ s^2≤2*r+3*s+4))
    (hx : 2≤x)
    (hraw : E+x*(d*(d-1)/2)+r^2+(d-s)*(d-s-1)/2*B ≤
      z*(d*(d-1)/2)+d*z+s*K+H^2) :
    E ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  let y := d-2*z
  let u := max (-y) 0
  have hu : 0≤u := le_max_right _ _
  have hdu : 2*z-u≤d := by
    change 2*z-max (-(d-2*z)) 0≤d
    linarith only [le_max_left (-(d-2*z)) (0:ℝ)]
  have hu' : 3*u≤z := by
    dsimp only [u,y]
    rcases le_total (-(d-2*z)) 0 with h | h
    · rw [max_eq_right h]; linarith only [hz]
    · rw [max_eq_left h]; linarith only [hd]
  have huy : u^2≤y^2 := by
    dsimp only [u]
    rcases le_total (-y) 0 with h | h
    · rw [max_eq_right h]; nlinarith only [sq_nonneg y]
    · rw [max_eq_left h]; nlinarith only
  have hc := breadth_pays_mixed_cost hz hd hs hr hH hB hRH hHB hK hcore htri hu hdu hu'
  have hD : 0≤d*(d-1)/2 := by
    have hh : 1≤d := by linarith only [hz,hd]
    exact div_nonneg (mul_nonneg (by linarith only [hh]) (sub_nonneg.mpr hh)) (by norm_num)
  have hpaid := mul_nonneg (sub_nonneg.mpr hx) hD
  have he : E ≤ z*(d*(d-1)/2)+d*z-2*(d*(d-1)/2)+z*y^2/48 := by
    nlinarith only [hc,hraw,hpaid,mul_nonneg (show 0≤z by linarith only [hz]) (sub_nonneg.mpr huy)]
  have hgap : (4*d+z)/54-z/48≥m/24 := by linarith only [hd,hm',hz]
  have h₁ : (2/27:ℝ)*m^3-z*d^2/2=(4*d+z)*y^2/54 := by rw [← hm']; dsimp only [y]; ring
  have h₂ : d^2-d*z/2=m^2/3+m*y/2+y^2/6 := by rw [← hm']; dsimp only [y]; ring
  have h₃ := mul_nonneg (sub_nonneg.mpr hgap) (sq_nonneg y)
  have h₄ := mul_nonneg (show 0≤m by linarith only [hm]) (sq_nonneg (y+6))
  have h₅ := mul_nonneg (show 0≤m by linarith only [hm]) (sub_nonneg.mpr hm)
  nlinarith only [he,h₁,h₂,h₃,h₄,h₅,sq_nonneg y,hm',hz]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.breadth_pays_mixed_cost' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.breadth_pays_mixed_cost

/-- info: 'Erdos1160.Higman.two_excess_breadth_log_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.two_excess_breadth_log_budget
