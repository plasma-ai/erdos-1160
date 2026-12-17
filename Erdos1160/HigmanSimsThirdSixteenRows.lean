module

public import Erdos1160.HigmanSimsThirdSixteenBudget
public import Erdos1160.HigmanSimsSubsetLogCount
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

/-- At high and low ranks the cubic rank gap pays every raw chart of third height four. -/
private theorem third_sixteen_extreme_real {m d z E : ℝ} (hm : 256 ≤ m) (hd : 0≤d) (hz : 0≤z) (hdz : d+z=m)
    (hgap : 2*d≤m ∨ 4*m≤5*d) (hE : E ≤ z*d^2/2+4*d*z+9*d+16) :
    E ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  let y := d-2*z
  have he : (2/27:ℝ)*m^3-z*d^2/2=(m+3*d)*y^2/54 := by rw [← hdz]; dsimp only [y]; ring
  have hM : 0≤m := hm.trans' (by norm_num)
  have hy : m^3 ≤ 3*((m+3*d)*y^2) := by
    rcases hgap with hl | hh
    · have h := mul_nonneg_of_nonpos_of_nonpos (show 2*y+m≤0 by dsimp only [y]; linarith only [hl,hdz])
        (show 2*y-m≤0 by dsimp only [y]; linarith only [hl,hdz,hM])
      have hs : m^2 ≤ 4*y^2 := by nlinarith only [h]
      by_cases h9 : m≤9*d
      · have hcoef : 4*m≤3*(m+3*d) := by linarith only [h9]
        nlinarith only [mul_le_mul_of_nonneg_left hs hM,mul_le_mul_of_nonneg_right hcoef (sq_nonneg y)]
      · have hy' : y≤-m := by dsimp only [y]; linarith only [h9,hdz,hM]
        have hyy := mul_nonneg_of_nonpos_of_nonpos (show y+m≤0 by linarith only [hy'])
          (show y-m≤0 by linarith only [hy',hM])
        nlinarith only [mul_nonneg hM hyy,mul_nonneg hM (sq_nonneg y),mul_nonneg hd (sq_nonneg y)]
    · have h := mul_nonneg (show 0≤5*y-2*m by dsimp only [y]; linarith only [hh,hdz])
        (show 0≤5*y+2*m by dsimp only [y]; linarith only [hh,hdz,hM])
      have hs : 4*m^2≤25*y^2 := by nlinarith only [h]
      have hc : 3*m≤m+3*d := by linarith only [hh,hM]
      nlinarith only [mul_le_mul_of_nonneg_left hs hM,mul_le_mul_of_nonneg_right hc (sq_nonneg y),
        mul_nonneg hM (sq_nonneg y)]
  nlinarith only [hE,he,hy,hdz,hz,hm,sq_nonneg (d-z),
    mul_le_mul_of_nonneg_right hm (sq_nonneg m),mul_le_mul_of_nonneg_right hm hM]

/-- Eight wedges per row fit once the core has ten generators in the middle-rank band. -/
theorem third_sixteen_wedge_of_large_core {m d z r s E : ℕ} (hm : 256≤m) (hdz : d+z=m)
    (hband : m≤2*d ∧ 5*d≤4*m) (hrz : r+4≤z) (h10 : 10≤s)
    (hprice : E+(s-2)*d.choose 2 ≤ z*d.choose 2+d*z+r^2+18*d*(s-2)+4*s*r+8*s+16) :
    (E:ℝ) ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  let q := s-2
  let D := d.choose 2
  change E+q*D ≤ z*D+d*z+r^2+18*d*q+4*s*r+8*s+16 at hprice
  have hmR : (256:ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (m:ℝ) ≤ 2*d := by exact_mod_cast hband.1
  have hzR : (z:ℝ)=(m:ℝ)-d := by exact_mod_cast (show (z:ℤ)=(m:ℤ)-d by omega)
  have hrR : (r:ℝ)≤(z:ℝ)-4 := by exact_mod_cast (show (r:ℤ)≤(z:ℤ)-4 by omega)
  have hDR : (D:ℝ)=(d:ℝ)*(d-1)/2 := Nat.cast_choose_two ℝ d
  have hcostR := (Nat.cast_le (α := ℝ)).mpr hprice
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hcostR
  have hqR : (q:ℝ)=(s:ℝ)-2 := by dsimp [q]; rw [Nat.cast_sub (by omega : 2≤s)]; norm_num
  have hd128 : (128:ℝ)≤d := by exact_mod_cast (show 128≤d by omega)
  have hrd : (r:ℝ)≤d := by exact_mod_cast (show r≤d by omega)
  have hdif : 18*(d:ℝ)+4*r+8 ≤ D := by
    nlinarith only [hDR,mul_le_mul_of_nonneg_right hd128 (Nat.cast_nonneg (α := ℝ) d),hrd,hd128]
  have hineq := mul_nonneg (show (0:ℝ)≤s-10 by exact_mod_cast (show (0:ℤ)≤(s:ℤ)-10 by omega)) (sub_nonneg.mpr hdif)
  have hn := third_sixteen_wedge_real hmR hdR
  dsimp only at hn
  rw [← hzR,← hDR] at hn
  change (E:ℝ)≤_
  rw [hqR] at hcostR
  have hsqr := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) r) hrR 2
  nlinarith only [hcostR,hineq,hn,hsqr,hrR]

/-- The small-core alternatives at all first-layer excesses. -/
private theorem third_sixteen_small_row {m d z r s x B E : ℕ} (hm : 256≤m) (hdz : d+z=m)
    (hband : m≤2*d ∧ 5*d≤4*m) (hsd : s≤d) (hs : s≤9 ∨ 9*s≤r+57)
    (horder : x≤1 → r+4+x=z) (hb : 1≤B) (hbinary : x=0 → 2≤B)
    (hraw : E+x*d.choose 2+r^2+(d-s).choose 2*B ≤ z*d.choose 2+d*z+s*(4*r+8)+16) :
    (E:ℝ) ≤ simsSubsetLogBudget m d := by
  let D := d.choose 2
  let Q := (d-s).choose 2
  change E+x*D+r^2+Q*B ≤ z*D+d*z+s*(4*r+8)+16 at hraw
  have hmR : (256:ℝ)≤m := by exact_mod_cast hm
  have hdR : (m:ℝ)≤2*d := by exact_mod_cast hband.1
  have hzR : (z:ℝ)=(m:ℝ)-d := by exact_mod_cast (show (z:ℤ)=(m:ℤ)-d by omega)
  have hDR : (D:ℝ)=(d:ℝ)*(d-1)/2 := Nat.cast_choose_two ℝ d
  by_cases hx2 : 2≤x
  · have hledger : s*(4*r+8)+16≤r^2+2*m := by
      rcases hs with hs | hs
      · have hmul := Nat.mul_le_mul_right (4*r+8) hs
        zify at hmul hm ⊢
        nlinarith only [hmul,hm,sq_nonneg ((r:ℤ)-18)]
      · have hmul := Nat.mul_le_mul_right (4*r+8) hs
        zify at hmul hm ⊢
        nlinarith only [hmul,hm,sq_nonneg (5*(r:ℤ)-118)]
    have h : E+2*D ≤ z*D+d*z+2*m := by
      have h' := Nat.mul_le_mul_right D hx2
      omega
    have he := (Nat.cast_le (α := ℝ)).mpr h
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he
    have hn := third_sixteen_extra_real hmR hdR
    dsimp only at hn
    rw [← hzR,← hDR] at hn
    unfold simsSubsetLogBudget higmanExponent
    push_cast
    rw [← hzR]
    nlinarith only [he,hn]
  have hz := horder (by omega)
  have hsmall : 9*s≤r+57 := by omega
  let t : ℝ := ((r:ℝ)+57)/9
  have hst : (s:ℝ)≤t := by
    have h : 9*(s:ℝ)≤r+57 := by exact_mod_cast hsmall
    dsimp only [t]; linarith only [h]
  have hrz : (r:ℝ)≤z := by exact_mod_cast (show r≤z by omega)
  have htd : 1+t≤(d:ℝ) := by dsimp only [t]; linarith only [hrz,hzR,hdR,hmR]
  have hQ := mul_nonneg (sub_nonneg.mpr hst) (show 0≤2*(d:ℝ)-t-s-1 by linarith only [hst,htd])
  have hM := mul_le_mul_of_nonneg_right hst (show 0≤4*(r:ℝ)+8 by positivity)
  have hQR : (Q:ℝ)=((d:ℝ)-s)*(d-s-1)/2 := by
    dsimp only [Q]; rw [Nat.cast_choose_two,Nat.cast_sub hsd]
  unfold simsSubsetLogBudget higmanExponent
  push_cast
  rw [← hzR]
  by_cases hzero : x=0
  · have hh : E+r^2+2*Q≤z*D+d*z+s*(4*r+8)+16 := by
      have he := Nat.mul_le_mul_left Q (hbinary hzero)
      rw [hzero,Nat.zero_mul,Nat.add_zero] at hraw
      nlinarith only [hraw,he]
    have he := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at he
    have hrr : (r:ℝ)=(z:ℝ)-4 := by exact_mod_cast (show (r:ℤ)=(z:ℤ)-4 by omega)
    have hn := third_sixteen_binary_real hmR hdR
    dsimp only at hn
    rw [← hzR,← hrr,← hDR] at hn
    change _+t*(4*r+8)+16-_-((d:ℝ)-t)*(d-t-1) ≤ _ at hn
    nlinarith only [he,hn,hM,hQ,hQR]
  · have hh : E+D+r^2+Q≤z*D+d*z+s*(4*r+8)+16 := by
      have he := Nat.mul_le_mul_left Q hb
      rw [show x=1 by omega,Nat.one_mul] at hraw
      omega
    have he := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at he
    have hrr : (r:ℝ)=(z:ℝ)-5 := by exact_mod_cast (show (r:ℤ)=(z:ℤ)-5 by omega)
    have hn := third_sixteen_raw_real hmR hdR
    dsimp only at hn
    rw [← hzR,← hrr,← hDR] at hn
    change _+t*(4*r+8)+16-_-_-((d:ℝ)-t)*(d-t-1)/2 ≤ _ at hn
    nlinarith only [he,hn,hM,hQ,hQR]

/-- Every ordinary-height-four row fits the subset or wedge census after accounting for its breadth. -/
theorem third_sixteen_row_cover {m d z r s x B E0 E : ℕ} (hm : 256≤m) (hdz : d+z=m)
    (hrz : r+4≤z) (hsd : s≤d) (hflag : s≤r+1) (horder : x≤1 → r+4+x=z)
    (hb : 1≤B) (hbinary : x=0 → 2≤B)
    (hraw : E0+x*d.choose 2+r^2+(d-s).choose 2*B ≤ z*d.choose 2+d*z+s*(4*r+8)+16)
    (hcost : E+(x+(s-2))*d.choose 2 ≤ z*d.choose 2+d*z+r^2+18*d*(s-2)+s*(4*r+8)+16) :
    (E0:ℝ) ≤ simsSubsetLogBudget m d ∨
      3≤s ∧ r+49≤9*(s-1) ∧ (E:ℝ) ≤ simsLogProfileBudget m := by
  by_cases hband : m≤2*d ∧ 5*d≤4*m
  · by_cases hg : r+49≤9*(s-1) ∧ 10≤s
    · right
      have he : E+(s-2)*d.choose 2≤z*d.choose 2+d*z+r^2+18*d*(s-2)+4*s*r+8*s+16 := by
        have h := Nat.mul_le_mul_right (d.choose 2) (Nat.le_add_left (s-2) x)
        nlinarith only [h,hcost]
      exact ⟨by omega,hg.1,third_sixteen_wedge_of_large_core hm hdz hband hrz hg.2 he⟩
    · exact Or.inl (third_sixteen_small_row hm hdz hband hsd (by omega) horder hb hbinary hraw)
  left
  have hgap : 2*(d:ℝ)≤m ∨ 4*(m:ℝ)≤5*d := by exact_mod_cast (show 2*d≤m ∨ 4*m≤5*d by omega)
  have he : E0 ≤ z*d.choose 2+4*d*z+9*d+16 := by
    have hsr := Nat.mul_le_mul hsd (by omega : r≤z)
    have hsmall : s*r≤r^2+s := by
      by_cases hr : s≤r
      · nlinarith only [Nat.mul_le_mul_right r hr,Nat.zero_le s]
      · rw [show s=r+1 by omega]; nlinarith
    nlinarith only [hraw,hsd,hsr,hsmall,Nat.zero_le (x*d.choose 2),Nat.zero_le ((d-s).choose 2*B)]
  have hh := (Nat.cast_le (α := ℝ)).mpr he
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_choose_two] at hh
  apply le_trans _ ((simsLogProfileBudget_le_rankLog hm).trans (simsRankLogBudget_le_subsetLog hm))
  apply third_sixteen_extreme_real (z := (z:ℝ)) (by exact_mod_cast hm) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (by exact_mod_cast hdz) hgap
  nlinarith only [hh,mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (Nat.cast_nonneg (α := ℝ) d)]

end Erdos1160.Higman
