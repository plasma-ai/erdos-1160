module

public import Erdos1160.HigmanSimsFiniteCriticalBand
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.RefinedBounds

/-! # Rank coverage in the finite binary count -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- At lower ranks the cubic deficit pays the mixed term using the actual core cap. -/
private theorem finite_log_of_small_rank_with_small_core {m d z E : ℝ}
    (hz : 65536≤z) (hd : 0≤d) (hhi : 10*d≤17*z) (hm : d+z=m)
    (hE : E≤z*(d*(d-1)/2)+d*z+z^3/280+z^2) :
    E≤(2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  have hz₀ : 0≤z := by linarith only [hz]
  have hdeficit : z^3/120≤(4*d+z)*(d-2*z)^2/54 := by
    by_cases hl : d≤z
    · have hsq : z^2≤(d-2*z)^2 := by
        nlinarith only [mul_nonneg (show 0≤2*z-d-z by linarith only [hl])
          (show 0≤2*z-d+z by linarith only [hl,hz₀])]
      have hp := mul_le_mul (show z≤4*d+z by linarith only [hd]) hsq
        (sq_nonneg z) (show 0≤4*d+z by linarith only [hd,hz₀])
      nlinarith only [hp,pow_nonneg hz₀ 3]
    · have hsq : (9/100:ℝ)*z^2≤(d-2*z)^2 := by
        nlinarith only [mul_nonneg (show 0≤2*z-d-3*z/10 by linarith only [hhi])
          (show 0≤2*z-d+3*z/10 by linarith only [hhi,hz₀])]
      have hp := mul_le_mul (show 5*z≤4*d+z by linarith only [hl]) hsq
        (mul_nonneg (by norm_num) (sq_nonneg z)) (show 0≤4*d+z by linarith only [hd,hz₀])
      nlinarith only [hp]
  have hprice : (8/25:ℝ)*m^2+d*z/2+z^3/280+z^2≤z^3/120 := by
    have hmsq : m^2≤(27/10*z)^2 := by
      nlinarith only [mul_nonneg (show 0≤27*z/10-m by linarith only [hm,hhi])
        (show 0≤27*z/10+m by linarith only [hm,hd,hz₀])]
    nlinarith only [hmsq,mul_nonneg (sub_nonneg.mpr hhi) hz₀,
      mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg z)]
  have hdiff : (2/27:ℝ)*m^3-z*d^2/2=(4*d+z)*(d-2*z)^2/54 := by rw [←hm]; ring
  nlinarith only [hdeficit,hprice,hdiff,hE]

/-- Outside the wider critical rank interval the squared rank gap pays the tail cost. -/
private theorem finite_wide_rank_square {d z : ℝ} (hz : 65536≤z)
    (h : 40*d≤79*z ∨ 81*z≤40*d) : 40*z≤(d-2*z)^2 := by
  have hz₀ : 0≤z := by linarith only [hz]
  have hsq : z^2≤1600*(d-2*z)^2 := by
    rcases h with h | h
    · nlinarith only [mul_nonneg (show 0≤40*(2*z-d)-z by linarith only [h])
        (show 0≤40*(2*z-d)+z by linarith only [h,hz₀])]
    · nlinarith only [mul_nonneg (show 0≤40*(d-2*z)-z by linarith only [h])
        (show 0≤40*(d-2*z)+z by linarith only [h,hz₀])]
  nlinarith only [hsq,mul_nonneg hz₀ (sub_nonneg.mpr hz),hz₀]

/-- The upper and intermediate wedge ranges suffice once the complement reaches 65536. -/
theorem not_deepOrdinaryThird_of_finite_wide_rank {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 65536≤m-Group.rank G)
    (hmidrank : m-Group.rank G+16384≤2*Group.rank G) :
    ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  intro h
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change 65536≤z at hz
  change z+16384≤2*d at hmidrank
  by_cases hband : 79*z≤40*d ∧ 40*d≤81*z
  · exact not_deepOrdinaryThird_of_finite_wide_critical_band hG hz hband.1 hband.2 h
  have hp : ParityMiddleRankRemainder m G := h.1.1
  have hmid := hp.1.1.1.1.2.1
  have hdm : d≤m := by dsimp only [z] at hz; omega
  have hdz : d+z=m := Nat.add_sub_of_le hdm
  have hhigh : d≤5*z := by dsimp only [d,z]; omega
  have hc : 3≤m := by omega
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let B := P.totalBreadth
  let F := Nat.card P.sites.Mixed
  let T := P.higherPairs
  let Q := (d-s).choose 2
  have ht : s≤95 ∨ ¬r+4≤(s-1).choose 2 := by
    by_contra! hh
    apply hp.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,Or.inr ⟨S,hcore,hsecond,by omega,hh.2,?_⟩⟩
    by_cases hi : 5*z≤3*d
    · exact Or.inl hi
    · exact Or.inr (Or.inl ⟨hmidrank,show 3*d≤5*z by omega⟩)
  have ho := first_excess_split (P := P) hc
  have hr := layerSize_le_height P 2
  change d+P.firstExcess+P.height 2+H=m at ho
  have hRH : r+H≤z := by dsimp only [r]; omega
  have hs := simsCore_sq_le_three_mul_of_triangular_complement (show 3072≤z by omega)
    (show r≤z by omega) ht
  have hzR : (65536:ℝ)≤z := by exact_mod_cast hz
  have hsr := finite_third_core_fraction hzR (Nat.cast_nonneg s) (by exact_mod_cast hs)
  have hH := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) H)
    (show (H:ℝ)≤z by exact_mod_cast (show H≤z by omega)) 2
  apply h.2.1
  refine ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,?_⟩⟩
  by_cases hlo : 10*d≤17*z
  · apply finite_log_of_small_rank_with_small_core hzR (Nat.cast_nonneg d)
      (by exact_mod_cast hlo) (by exact_mod_cast hdz)
    have hbase : P.totalExponent≤z*d.choose 2+d*z+s*(r*H+T)+H^2 :=
      le_trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
        (W.totalExponent_add_firstExcess_le hc)
    have hbaseR := (Nat.cast_le (α := ℝ)).mpr hbase
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two] at hbaseR
    have hK : 2*(r*H+T)≤z^2 := (height_pair_bounds (P := P) hc).2.1
    have hKR := (Nat.cast_le (α := ℝ)).mpr hK
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hKR
    have hmix : (s:ℝ)*((r:ℝ)*H+T)≤(z:ℝ)^3/280 := by
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.mpr hKR),
        mul_nonneg (sq_nonneg (z:ℝ)) (sub_nonneg.mpr hsr)]
    nlinarith only [hbaseR,hH,hmix]
  have hd : 17*z≤10*d := by omega
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  have hq : (7/5:ℝ)*(z:ℝ)^2≤Q := by
    dsimp only [Q]
    rw [Nat.cast_choose_two,Nat.cast_sub hsd]
    have h₁ : (168/100:ℝ)*z≤d-s-1 := by
      linarith only [hsr,hzR,show 17*(z:ℝ)≤10*d by exact_mod_cast hd]
    have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (show 0≤(d:ℝ)-s-1+(168/100)*z by linarith only [h₁,hzR])
    nlinarith only [h₂,h₁,hzR,sq_nonneg (z:ℝ)]
  have hord := W.finite_third_ordered_mixed_cost hc hz ht
  change ((F*H+s*T:ℕ):ℝ)≤(7/5:ℝ)*(z:ℝ)^2*B at hord
  push_cast only [Nat.cast_mul,Nat.cast_add] at hord
  have hraw := W.totalExponent_add_firstExcess_le_ordered hc
  change P.totalExponent+P.firstExcess*d.choose 2+r^2+Q*B≤z*d.choose 2+d*z+F*H+s*T+H^2 at hraw
  have hn : P.totalExponent+Q*B≤z*d.choose 2+d*z+F*H+s*T+H^2 := by omega
  have hR := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two] at hR
  have hE : (P.totalExponent:ℝ)≤(z:ℝ)*((d:ℝ)*(d-1)/2)+d*z+z^2 := by
    nlinarith only [hR,hord,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) B),hH]
  have hfar : 40*d≤79*z ∨ 81*z≤40*d := by omega
  have hfarR : 40*(d:ℝ)≤79*(z:ℝ) ∨ 81*(z:ℝ)≤40*(d:ℝ) := by exact_mod_cast hfar
  have hgap := finite_wide_rank_square hzR hfarR
  exact finite_log_of_rank_square (Nat.cast_nonneg z) (by exact_mod_cast (show 5*z≤3*d by omega))
    (by exact_mod_cast hhigh) (by exact_mod_cast hdz) hgap hE

end Erdos1160
