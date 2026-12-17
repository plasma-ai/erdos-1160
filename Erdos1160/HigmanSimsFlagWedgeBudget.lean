module

public import Erdos1160.HigmanSimsFlagWedgeExponent
public import Erdos1160.HigmanSimsLowRankBudget
public import Erdos1160.HigmanSimsFiniteFlagReserve

/-!
# Cubic gap for low binary ranks with a flag saving
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The flag removes enough weight-two positions for all low binary ranks,
independently of the distribution of the later heights. -/
theorem flagWedge_intermediateRank_budget {d z s r H F m : ℕ} (hm : d+z=m) (hr : r+H=z)
    (hz : 8192 ≤ z) (hlo : 3*d ≤ 5*z) (hs : 2 ≤ s) (hsd : s ≤ d) (hq : s-2 ≤ r)
    (hF : F+(s-1).choose 2 ≤ s*r) :
    let q := s-2
    let D := d.choose 2
    (((r-q)*D+r^2+2*d*q+H*(D-r)+F*H+s*(H^2/2):ℕ):ℝ) ≤
      (2/27:ℝ)*m^3-5*m^2 := by
  intro q D
  have hzr : r ≤ z := by omega
  have hbr : (r-q)*D+H*(D-r) ≤ (z-q)*D := by
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left H (Nat.sub_le D r)) _).trans_eq ?_
    rw [← Nat.add_mul]; congr 1; dsimp only [q]; omega
  have hbrR := (Nat.cast_le (α := ℝ)).mpr hbr
  push_cast only [Nat.cast_add,Nat.cast_mul] at hbrR
  rw [Nat.cast_sub (show q ≤ z from hq.trans hzr)] at hbrR
  have hh : (↑(H^2/2:ℕ):ℝ) ≤ (H:ℝ)^2/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    exact_mod_cast Nat.div_mul_le_self (H^2) 2
  have he : (r:ℝ)+H=z := by exact_mod_cast hr
  have hm' : (d:ℝ)+z=m := by exact_mod_cast hm
  have hq' : (q:ℝ) = s-2 := Nat.cast_sub hs
  have hD : (D:ℝ) = (d:ℝ)*((d:ℝ)-1)/2 := Nat.cast_choose_two ℝ d
  have hcut := (Nat.cast_le (α := ℝ)).mpr hF
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_choose_two,Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at hcut
  have hsave := mul_le_mul_of_nonneg_right hcut (Nat.cast_nonneg (α := ℝ) H)
  have hsh := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) s)
  have hsr : (s:ℝ) ≤ r+2 := by exact_mod_cast (show s ≤ r+2 by omega)
  have hleft := mul_le_mul_of_nonneg_right hsr (show 0 ≤ (s:ℝ)*r by positivity)
  have hsz : (s:ℝ) ≤ d := by exact_mod_cast hsd
  have hsH := mul_le_mul hsz (show (H:ℝ) ≤ z by linarith only [he,Nat.cast_nonneg (α := ℝ) r])
    (Nat.cast_nonneg (α := ℝ) H) (Nat.cast_nonneg (α := ℝ) d)
  have hsr' := mul_le_mul hsz (show (r:ℝ) ≤ z by exact_mod_cast hzr)
    (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) d)
  have hsd' := mul_le_mul_of_nonneg_right hsz (Nat.cast_nonneg (α := ℝ) d)
  have hr' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) r) (show (r:ℝ) ≤ z by exact_mod_cast hzr) 2
  have hbudget := finite_flag_cubic_reserve (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) s)
    hsz (by exact_mod_cast hz) hm' (by exact_mod_cast hlo)
  rw [hD,hq'] at hbrR
  rw [← hm'] at hbudget ⊢
  rw [← he] at hbudget hbrR hsH hsr' hr' ⊢
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [hD,hq']
  nlinarith only [hbrR,hbudget,hsH,hsr',hr',hsd',hleft,hsave,hsh,
    sq_nonneg (d:ℝ),sq_nonneg (r:ℝ),sq_nonneg (H:ℝ),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) r),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) H),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (Nat.cast_nonneg (α := ℝ) H),
    Nat.cast_nonneg (α := ℝ) H,Nat.cast_nonneg (α := ℝ) d]

/-- The finite low-rank flag budget is a subrange of the intermediate-rank budget. -/
theorem flagWedge_finite_lowRank_budget {d z s r H F m : ℕ} (hm : d+z=m) (hr : r+H=z)
    (hz : 65536 ≤ z) (hlo : 8*d ≤ 5*z) (hs : 2 ≤ s) (hsd : s ≤ d) (hq : s-2 ≤ r)
    (hF : F+(s-1).choose 2 ≤ s*r) :
    let q := s-2
    let D := d.choose 2
    (((r-q)*D+r^2+2*d*q+H*(D-r)+F*H+s*(H^2/2):ℕ):ℝ) ≤
      (2/27:ℝ)*m^3-5*m^2 :=
  flagWedge_intermediateRank_budget hm hr (by omega) (by omega) hs hsd hq hF

/-- The flag removes enough weight-two positions for all low binary ranks,
independently of the distribution of the later heights. -/
theorem flagWedge_lowRank_budget {d z s r H F m : ℕ} (hm : d+z=m) (hr : r+H=z)
    (hz : 1048576 ≤ z) (hlo : 5*d ≤ 3*z) (hs : 2 ≤ s) (hsd : s ≤ d) (hq : s-2 ≤ r)
    (hF : F+(s-1).choose 2 ≤ s*r) :
    let q := s-2
    let D := d.choose 2
    (((r-q)*D+r^2+2*d*q+H*(D-r)+F*H+s*(H^2/2):ℕ):ℝ) ≤
      (2/27:ℝ)*m^3-5*m^2 :=
  flagWedge_finite_lowRank_budget hm hr (by omega) (by omega) hs hsd hq hF

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.flagWedge_lowRank_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.flagWedge_lowRank_budget
