module

public import Erdos1160.HigmanSimsThirdEightRows
public import Erdos1160.HigmanSimsRankLogCount

/-! # Binary order-eight charts with two positive breadth credits -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Two positive breadths pay the small core. A large core uses eight wedges per leading row. -/
theorem binary_third_eight_row_cover {m d z r s E0 E : ℕ} (hm : 256≤m) (hdz : d+z=m)
    (hrz : r+3=z) (hsd : s≤d) (hband : m≤2*d ∧ 5*d≤4*m)
    (hraw : E0+r^2+2*(d-s).choose 2 ≤ z*d.choose 2+d*z+s*(3*r+4)+9)
    (hcost : E+(s-2)*d.choose 2 ≤ z*d.choose 2+d*z+r^2+18*d*(s-2)+3*s*r+4*s+9) :
    (E0:ℝ) ≤ simsRankLogBudget m d ∨
      3≤s ∧ r+49≤9*(s-1) ∧ (E:ℝ) ≤ simsLogProfileBudget m := by
  by_cases hg : r+49≤9*(s-1)
  · have h10 : 10≤s := by omega
    exact Or.inr ⟨by omega,hg,third_eight_wedge_of_large_core hm hdz hband hrz.le h10 hcost⟩
  left
  let t : ℝ := ((r:ℝ)+57)/9
  have hmR : (256:ℝ) ≤ m := by exact_mod_cast hm
  have hdR : (m:ℝ) ≤ 2*d := by exact_mod_cast hband.1
  have hzR : (z:ℝ)=(m:ℝ)-d := by exact_mod_cast (show (z:ℤ)=(m:ℤ)-d by omega)
  have hrR : (r:ℝ)=(z:ℝ)-3 := by exact_mod_cast (show (r:ℤ)=(z:ℤ)-3 by omega)
  have hst : (s:ℝ)≤t := by
    have h : 9*(s:ℝ) ≤ r+57 := by exact_mod_cast (show 9*s≤r+57 by omega)
    dsimp only [t]; linarith only [h]
  have htd : 1+t≤(d:ℝ) := by dsimp only [t]; linarith only [hrR,hzR,hdR,hmR]
  have hQ := mul_nonneg (sub_nonneg.mpr hst) (show 0≤2*(d:ℝ)-t-s-1 by linarith only [hst,htd])
  have hM := mul_le_mul_of_nonneg_right hst (show 0≤3*(r:ℝ)+4 by positivity)
  have hr := (Nat.cast_le (α := ℝ)).mpr hraw
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two,Nat.cast_sub hsd] at hr
  have hn := third_eight_binary_real hmR hdR
  dsimp only at hn
  rw [← hzR,← hrR] at hn
  change _+(t:ℝ)*(3*r+4)+9-_-((d:ℝ)-t)*(d-t-1) ≤ _ at hn
  unfold simsRankLogBudget higmanExponent
  push_cast
  nlinarith only [hr,hQ,hM,hn]

end Erdos1160.Higman
