module

public import Erdos1160.HigmanSimsFiniteCriticalBand
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.RefinedBounds

/-! # The finite binary count below exponent 1581055 -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- Above exponent 1581054 the intermediate wedge rank alternative applies
at every complement below 1048576. The remaining rank must be in the critical band. -/
theorem not_deepOrdinaryThird_of_finite_critical_endpoint {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hm : 1581055≤m) : ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  intro h
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  by_cases hlarge : 1048576≤z
  · exact not_deepOrdinaryThird_of_million_complement hG hlarge h
  have hp : ParityMiddleRankRemainder m G := h.1.1
  have hmid := hp.1.1.1.1.2.1
  have hdm : d≤m := by dsimp only [d]; omega
  have hdz : d+z=m := Nat.add_sub_of_le hdm
  have hhigh : d≤5*z := by dsimp only [z,d]; omega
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
    · exact Or.inr (Or.inl ⟨by change z+16384≤2*d;omega,by change 3*d≤5*z;omega⟩)
  have ho := first_excess_split (P := P) hc
  have hr := layerSize_le_height P 2
  change d+P.firstExcess+P.height 2+H=m at ho
  have hRH : r+H≤z := by dsimp only [r]; omega
  have hs := simsCore_sq_le_three_mul_of_triangular_complement (show 3072≤z by omega)
    (show r≤z by omega) ht
  have hg := hp.1.rank_gap_lt W hdm hc le_rfl
  change ((d:ℝ)-2*z)^2<189*(m:ℝ)+27*s*z at hg
  have hz : 400000≤z := by
    by_contra! he
    have hs' : s≤1100 := by
      by_contra! hn
      have hh := Nat.pow_le_pow_left (show 1100≤s by omega) 2
      omega
    have hpos : (380000:ℝ)≤(d:ℝ)-2*z := by
      have hh := (Nat.cast_le (α := ℝ)).mpr (show 380000+2*z≤d by omega)
      push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
      linarith only [hh]
    have hsqr := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤380000) hpos 2
    have hsr := (Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul hs' (show z≤400000 by omega))
    push_cast only [Nat.cast_mul,Nat.cast_ofNat] at hsr
    nlinarith only [hg,hsqr,hsr,show (m:ℝ)≤2400000 by exact_mod_cast (show m≤2400000 by omega)]
  have hzR : (400000:ℝ)≤z := by exact_mod_cast hz
  have hz₀ := Nat.cast_nonneg (α := ℝ) z
  have hsr : 350*(s:ℝ)≤z := by
    by_contra! hn
    have hh := mul_pos (sub_pos.mpr hn) (show 0<350*(s:ℝ)+z by
      linarith only [hzR,Nat.cast_nonneg (α := ℝ) s])
    nlinarith only [hh,show (s:ℝ)^2≤3*z by exact_mod_cast hs,mul_nonneg hz₀ (sub_nonneg.mpr hzR)]
  have hd : 17*z≤10*d := by
    by_contra! hn
    have hh := (Nat.cast_lt (α := ℝ)).mpr hn
    push_cast only [Nat.cast_mul,Nat.cast_ofNat] at hh
    have hv := mul_nonneg (show 0≤10*(2*(z:ℝ)-d)-3*z by linarith only [hh])
      (show 0≤10*(2*(z:ℝ)-d)+3*z by linarith only [hh,hz₀])
    have hlin : (m:ℝ)≤6*z := by exact_mod_cast (show m≤6*z by omega)
    nlinarith only [hv,hg,hlin,mul_nonneg hz₀ (sub_nonneg.mpr hsr),mul_nonneg hz₀ (sub_nonneg.mpr hzR)]
  by_cases hband : 199*z≤100*d ∧ 100*d≤201*z
  · exact not_deepOrdinaryThird_of_finite_critical_band hG (by change 65536≤z;omega) hband.1 hband.2 h
  have hfar : 100*d≤199*z ∨ 201*z≤100*d := by omega
  have hgap : 40*(z:ℝ)≤((d:ℝ)-2*z)^2 := by
    have hh : (z:ℝ)^2≤10000*((d:ℝ)-2*z)^2 := by
      rcases hfar with h | h
      · have h' : 100*(d:ℝ)≤199*z := by exact_mod_cast h
        nlinarith only [mul_nonneg (show 0≤100*(2*(z:ℝ)-d)-z by linarith only [h'])
          (show 0≤100*(2*(z:ℝ)-d)+z by linarith only [h',hz₀])]
      · have h' : 201*(z:ℝ)≤100*d := by exact_mod_cast h
        nlinarith only [mul_nonneg (show 0≤100*((d:ℝ)-2*z)-z by linarith only [h'])
          (show 0≤100*((d:ℝ)-2*z)+z by linarith only [h',hz₀])]
    nlinarith only [hh,mul_nonneg hz₀ (sub_nonneg.mpr hzR)]
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  have hq : (7/5:ℝ)*(z:ℝ)^2≤Q := by
    dsimp only [Q]
    rw [Nat.cast_choose_two,Nat.cast_sub hsd]
    have h₁ : (168/100:ℝ)*z≤d-s-1 := by
      linarith only [hsr,hzR,show 17*(z:ℝ)≤10*d by exact_mod_cast hd]
    have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (show 0≤(d:ℝ)-s-1+(168/100)*z by linarith only [h₁,hzR])
    nlinarith only [h₂,h₁,hzR,sq_nonneg (z:ℝ)]
  have hord := W.finite_third_ordered_mixed_cost hc (by change 65536≤z;omega) ht
  change ((F*H+s*T:ℕ):ℝ)≤(7/5:ℝ)*(z:ℝ)^2*B at hord
  push_cast only [Nat.cast_mul,Nat.cast_add] at hord
  have hraw := W.totalExponent_add_firstExcess_le_ordered hc
  change P.totalExponent+P.firstExcess*d.choose 2+r^2+Q*B≤z*d.choose 2+d*z+F*H+s*T+H^2 at hraw
  have hn : P.totalExponent+Q*B≤z*d.choose 2+d*z+F*H+s*T+H^2 := by omega
  have hR := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two] at hR
  have hE : (P.totalExponent:ℝ)≤(z:ℝ)*((d:ℝ)*(d-1)/2)+d*z+z^2 := by
    nlinarith only [hR,hord,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) B),
      pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) H) (show (H:ℝ)≤z by exact_mod_cast (show H≤z by omega)) 2]
  have hlog := finite_log_of_rank_square (m := (m:ℝ)) hz₀ (by exact_mod_cast (show 5*z≤3*d by omega))
    (by exact_mod_cast hhigh) (by exact_mod_cast hdz) hgap hE
  exact h.2.1 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,hlog⟩⟩

/-- The unconditional coefficient-nine power bound starts at threshold 1581056. -/
theorem powerUpperBound_finite_critical_endpoint : PowerUpperBound 1581056 9 := by
  apply powerUpperBound_of_nonabelian (C := 8) (by decide)
  apply nonabelianPowerBound_of_middleRank (C := 2) (by decide)
  apply nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family_from
    (M := 1581056) (C := 0) (by decide) (fun _ _ => False)
  · intro n hn
    simpa only [or_false] using gWith_simsLogProfile_le_higman hn
  · intro n hn _
    have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ (DeepOrdinaryThirdMiddleRankRemainder n G ∧ ¬ False)}=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,h,_⟩
      exact not_deepOrdinaryThird_of_finite_critical_endpoint hG (by omega) h
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero,zero_mul,le_refl]

/-- In the remaining finite rows the coefficient-seven count only needs
groups outside the one-percent band from rank complement 65536 onward. -/
def FiniteCriticalBandMiddleRankRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let d := Group.rank G
  let z := m-d
  FiniteMillionMiddleRankRemainder m G ∧ (65536≤z → 100*d<199*z ∨ 201*z<100*d)

/-- The finite predecessor table and the residual rows below exponent 1581055
suffice for the coefficient-sixteen bound at threshold 56. -/
theorem powerUpperBound_56_sixteen_of_finite_critical_band (hU : TwoGroupCountsBelow 256)
    (h : ∀ n, 256≤n → n<1581055 → (gWith (FiniteCriticalBandMiddleRankRemainder n) (2^n):ℝ)
      ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) : PowerUpperBound 56 16 := by
  apply powerUpperBound_56_sixteen_of_million_remainder hU
  intro n hn _
  have hdeep {G : FiniteGrp.{0}} (hr : FiniteMillionMiddleRankRemainder n G) :
      DeepOrdinaryThirdMiddleRankRemainder n G := hr.1.1.1.1.1.1.1.1
  by_cases hs : n<1581055
  · apply le_trans _ (h n hn hs)
    apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
    intro G hG hr
    refine ⟨hr,fun hz => ?_⟩
    by_contra! hh
    exact not_deepOrdinaryThird_of_finite_critical_band hG hz hh.1 hh.2 (hdeep hr)
  · have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ FiniteMillionMiddleRankRemainder n G}=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,hr⟩
      exact not_deepOrdinaryThird_of_finite_critical_endpoint hG (by omega) (hdeep hr)
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero]
    positivity

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_finite_critical_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_finite_critical_endpoint

/-- info: 'Erdos1160.powerUpperBound_56_sixteen_of_finite_critical_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_56_sixteen_of_finite_critical_band
