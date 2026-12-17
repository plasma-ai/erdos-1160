module

public import Erdos1160.HigmanSimsThirdEightBudget
public import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify

/-! # The choice between raw and eight-wedge rows -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- At high and low ranks the cubic rank gap pays every raw chart of third height three. -/
private theorem third_eight_extreme_real {m d z E : ℝ} (hm : 256 ≤ m) (hd : 0≤d) (hz : 0≤z) (hdz : d+z=m)
    (hgap : 2*d≤m ∨ 4*m≤5*d) (hE : E ≤ z*d^2/2+3*d*z+5*d+9) :
    E ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  let y := d-2*z
  have he : (2/27:ℝ)*m^3-z*d^2/2=(m+3*d)*y^2/54 := by rw [← hdz]; dsimp only [y]; ring
  have hM : 0≤m := hm.trans' (by norm_num)
  have hy : m^3 ≤ 4*((m+3*d)*y^2) := by
    rcases hgap with hl | hh
    · have h := mul_nonneg_of_nonpos_of_nonpos (show 2*y+m≤0 by dsimp only [y]; linarith only [hl,hdz])
        (show 2*y-m≤0 by dsimp only [y]; linarith only [hl,hdz,hM])
      have hs : m^2 ≤ 4*y^2 := by nlinarith only [h]
      nlinarith only [mul_le_mul_of_nonneg_left hs hM,mul_nonneg hd (sq_nonneg y)]
    · have h := mul_nonneg (show 0≤5*y-2*m by dsimp only [y]; linarith only [hh,hdz])
        (show 0≤5*y+2*m by dsimp only [y]; linarith only [hh,hdz,hM])
      have hs : 4*m^2≤25*y^2 := by nlinarith only [h]
      have hc : 3*m≤m+3*d := by linarith only [hh,hM]
      nlinarith only [mul_le_mul_of_nonneg_left hs hM,mul_le_mul_of_nonneg_right hc (sq_nonneg y),
        mul_nonneg hM (sq_nonneg y)]
  nlinarith only [hE,he,hy,hdz,hz,hm,sq_nonneg (d-z),
    mul_le_mul_of_nonneg_right hm (sq_nonneg m),mul_le_mul_of_nonneg_right hm hM]

/-- Eight wedges per row fit once the core has ten generators in the middle-rank band. -/
theorem third_eight_wedge_of_large_core {m d z r s E : ℕ} (hm : 256≤m) (hdz : d+z=m)
    (hband : m≤2*d ∧ 5*d≤4*m) (hrz : r+3≤z) (h10 : 10≤s)
    (hprice : E+(s-2)*d.choose 2 ≤ z*d.choose 2+d*z+r^2+18*d*(s-2)+3*s*r+4*s+9) :
    (E:ℝ) ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  let q := s-2
  let D := d.choose 2
  change E+q*D ≤ z*D+d*z+r^2+18*d*q+3*s*r+4*s+9 at hprice
  have hmR : (256:ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (m:ℝ) ≤ 2*d := by exact_mod_cast hband.1
  have hzR : (z:ℝ)=(m:ℝ)-d := by exact_mod_cast (show (z:ℤ)=(m:ℤ)-d by omega)
  have hrR : (r:ℝ)≤(z:ℝ)-3 := by exact_mod_cast (show (r:ℤ)≤(z:ℤ)-3 by omega)
  have hDR : (D:ℝ)=(d:ℝ)*(d-1)/2 := Nat.cast_choose_two ℝ d
  have hcostR := (Nat.cast_le (α := ℝ)).mpr hprice
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hcostR
  have hqR : (q:ℝ)=(s:ℝ)-2 := by dsimp [q]; rw [Nat.cast_sub (by omega : 2≤s)]; norm_num
  have hd128 : (128:ℝ)≤d := by exact_mod_cast (show 128≤d by omega)
  have hrd : (r:ℝ)≤d := by exact_mod_cast (show r≤d by omega)
  have hdif : 18*(d:ℝ)+3*r+4 ≤ D := by
    nlinarith only [hDR,mul_le_mul_of_nonneg_right hd128 (Nat.cast_nonneg (α := ℝ) d),hrd,hd128]
  have hineq := mul_nonneg (show (0:ℝ)≤s-10 by exact_mod_cast (show (0:ℤ)≤(s:ℤ)-10 by omega)) (sub_nonneg.mpr hdif)
  have hn := third_eight_wedge_real hmR hdR
  dsimp only at hn
  rw [← hzR,← hDR] at hn
  change (E:ℝ)≤_
  rw [hqR] at hcostR
  have hsqr := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) r) hrR 2
  nlinarith only [hcostR,hineq,hn,hsqr,hrR]

/-- At third height three either the raw row fits or eight wedges per leading row fit. -/
theorem third_eight_row_cover {m d z r s x E0 E : ℕ} (hm : 256≤m) (hdz : d+z=m) (hrz : r+4≤z)
    (hx' : 1≤x) (hsd : s≤d) (hflag : s≤r+1) (hsingle : x=1 → r+4=z)
    (hraw : E0+x*d.choose 2+r^2+(d-s).choose 2 ≤ z*d.choose 2+d*z+s*(3*r+4)+9)
    (hcost : E+(x+(s-2))*d.choose 2 ≤ z*d.choose 2+d*z+r^2+18*d*(s-2)+3*s*r+4*s+9)
    (hbase : E0+2*d.choose 2 ≤ z*d.choose 2+d*z+m → (E0:ℝ) ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2) :
    (E0:ℝ) ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 ∨
      3≤s ∧ r+49≤9*(s-1) ∧ (E:ℝ) ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  let D := d.choose 2
  let Q := (d-s).choose 2
  let q := s-2
  change E0+x*D+r^2+Q ≤ z*D+d*z+s*(3*r+4)+9 at hraw
  change E+(x+q)*D ≤ z*D+d*z+r^2+18*d*q+3*s*r+4*s+9 at hcost
  have hmR : (256:ℝ) ≤ m := by exact_mod_cast hm
  have hzR : (z:ℝ)=(m:ℝ)-d := by exact_mod_cast (show (z:ℤ)=(m:ℤ)-d by omega)
  have hrR : (r:ℝ)≤(z:ℝ)-3 := by exact_mod_cast (show (r:ℤ)≤(z:ℤ)-3 by omega)
  have hDR : (D:ℝ)=(d:ℝ)*(d-1)/2 := Nat.cast_choose_two ℝ d
  by_cases hband : m≤2*d ∧ 5*d≤4*m
  case neg =>
    left
    have hgap : 2*(d:ℝ)≤m ∨ 4*(m:ℝ)≤5*d := by exact_mod_cast (show 2*d≤m ∨ 4*m≤5*d by omega)
    have hcost : E0 ≤ z*D+3*d*z+5*d+9 := by
      have he := Nat.mul_le_mul hsd (by omega : r≤z)
      have hflag' : s≤r+1 := hflag
      have hs : s*r≤r^2+s := by
        by_cases hr : s≤r
        · nlinarith only [Nat.mul_le_mul_right r hr,Nat.zero_le s]
        · rw [show s=r+1 by omega]
          nlinarith
      nlinarith only [hraw,hsd,he,hs,Nat.zero_le (x*D),Nat.zero_le Q]
    have hR := (Nat.cast_le (α := ℝ)).mpr hcost
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hR
    apply third_eight_extreme_real (z := (z:ℝ)) hmR (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hdz) hgap
    rw [hDR] at hR
    nlinarith only [hR,mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (Nat.cast_nonneg (α := ℝ) d)]
  have hdR : (m:ℝ) ≤ 2*d := by exact_mod_cast hband.1
  by_cases hgap : r+49≤9*(s-1)
  · by_cases h10 : 10≤s
    case neg =>
      left
      have hr35 : r≤23 := by omega
      have htwo : 2≤x := by
        by_contra! hlow
        have := hsingle (by omega)
        omega
      have hmC : s*(3*r+4)+9 ≤ r^2+m := by
        have hmul := Nat.mul_le_mul_right (3*r+4) (show s≤9 by omega)
        zify at hmul hm ⊢
        nlinarith only [hmul,sq_nonneg (2*(r:ℤ)-27),hm]
      have he : E0+2*D ≤ z*D+d*z+m := by
        have hh := Nat.mul_le_mul_right D htwo
        omega
      exact hbase he
    right
    refine ⟨by omega,hgap,?_⟩
    have hprice : E+q*D ≤ z*D+d*z+r^2+18*d*q+3*s*r+4*s+9 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right D (Nat.le_add_left q x)) E).trans hcost
    exact third_eight_wedge_of_large_core hm hdz hband (by omega) h10 hprice
  · left
    by_cases hx2 : 2 ≤ x
    · have hsmall : 9*s ≤ r+57 := by omega
      have hcs : s*(3*r+4)+9 ≤ r^2+m := by
        have hmul := Nat.mul_le_mul_right (3*r+4) hsmall
        have hsquare := sq_nonneg (2*(r:ℤ)-30)
        zify at hmul hm ⊢
        nlinarith only [hmul,hm,hsquare]
      have he : E0+2*D ≤ z*D+d*z+m := by
        have hh := Nat.mul_le_mul_right D hx2
        omega
      exact hbase he
    have hx1 : x=1 := by omega
    have hrz' := hsingle hx1
    have hrEq : (r:ℝ)=(z:ℝ)-4 := by exact_mod_cast (show (r:ℤ)=(z:ℤ)-4 by omega)
    rw [hx1,Nat.one_mul] at hraw
    have hr := (Nat.cast_le (α := ℝ)).mpr hraw
    have hQR : (Q:ℝ)=((d:ℝ)-s)*((d:ℝ)-s-1)/2 := by
      dsimp only [Q]; rw [Nat.cast_choose_two,Nat.cast_sub hsd]
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hr
    let t : ℝ := ((r:ℝ)+57)/9
    have hst : (s:ℝ) ≤ t := by
      have h : 9*s ≤ r+57 := by omega
      have hh : 9*(s:ℝ) ≤ r+57 := by exact_mod_cast h
      dsimp only [t]; linarith only [hh]
    have hts : 0≤t-(s:ℝ) := sub_nonneg.mpr hst
    have htd : 1+t≤(d:ℝ) := by dsimp only [t]; linarith only [hrR,hzR,hdR,hmR]
    have hQ := mul_nonneg hts (show 0≤2*(d:ℝ)-t-s-1 by linarith only [hst,htd])
    have hM := mul_le_mul_of_nonneg_right hst (show 0≤3*(r:ℝ)+4 by positivity)
    have hn := third_eight_raw_real hmR hdR
    dsimp only at hn
    rw [← hzR,← hrEq,← hDR] at hn
    change _+(t:ℝ)*(3*r+4)+9-_-_-((d:ℝ)-t)*(d-t-1)/2 ≤ _ at hn
    nlinarith only [hr,hQR,hQ,hM,hn]

end Erdos1160.Higman
