module

public import Erdos1160.HigmanSimsFiniteBinaryExhaustion
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.RefinedBounds

/-! # The finite middle-rank count below rank complement 1048576 -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- Once the mixed-site estimate applies, the unpaid upper ranks obey a
quadratic gap bound for every first-layer radix. -/
theorem DeepOrdinaryThirdMiddleRankRemainder.finite_rank_sq_lt {m : ℕ} {G : FiniteGrp.{0}}
    (h : DeepOrdinaryThirdMiddleRankRemainder m G) (hG : Nat.card G=2^m)
    (hz : 900000≤m-Group.rank G) (hd : 5*(m-Group.rank G)≤3*Group.rank G) :
    ((Group.rank G:ℝ)-2*(m-Group.rank G:ℕ))^2<40*(m-Group.rank G:ℕ) := by
  by_contra! hgap
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  have hpar : ParityMiddleRankRemainder m G := h.1.1
  have hmid := hpar.1.1.1.1.2.1
  have hhi : d≤5*z := by dsimp only [d,z]; omega
  have hdm : d≤m := by change 900000≤m-d at hz; omega
  have hc : 3≤m := by omega
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  have ht : P.coreSize≤95 ∨ ¬P.layout.layerSize 2+4≤(P.coreSize-1).choose 2 := by
    by_contra! hh
    exact hpar.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,
      Or.inr ⟨S,hcore,hsecond,by omega,hh.2,Or.inl hd⟩⟩
  exact h.2.1 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl
    ⟨⟨W⟩,W.finite_rank_square_or_off_band_log hc hz hd hhi (Or.inl hgap) ht⟩⟩

/-- A rank complement of 1048576 suffices to eliminate the actual group,
independently of the order exponent. -/
theorem not_deepOrdinaryThird_of_million_complement {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 1048576≤m-Group.rank G) : ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  intro h
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change 1048576≤z at hz
  have hpar : ParityMiddleRankRemainder m G := h.1.1
  have h4 : FourthHeightMiddleRankRemainder m G := hpar.1.1.1
  have hdm : d≤m := by dsimp only [z] at hz; omega
  have hc : 3≤m := by have hh := Nat.sub_le m d; change z≤m at hh; omega
  have hd : 5*z<3*d := by
    by_contra! hlo
    exact hpar.2 (hasSimsParityRankBudgetProfile_of_lowRank hG rfl hc hz hlo)
  let a := (Nat.card (Abelianization G)).log2
  have hu : a≤d+1 := by
    by_contra! hlarge
    exact h.2.1 (hasSimsLogProfile_of_two_excess hG (by change 30000≤z; omega) hd.le (show d+2≤a by omega))
  have hne : a≠d+1 := h.not_singleExcess_of_million_complement hG hz
  have hA : a≤d := by omega
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,_,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  dsimp only [a] at hA
  rw [W.card_abelianization,Nat.log2_two_pow] at hA
  have hx : P.firstExcess=0 := by change P.height 1-d=0; omega
  have hgap := h.finite_rank_sq_lt hG (by change 900000≤z; omega) hd.le
  change ((d:ℝ)-2*z)^2<40*(z:ℝ) at hgap
  have hzR : (1048576:ℝ)≤z := by exact_mod_cast hz
  have hgap' : ((d:ℝ)-2*z)^2<((z:ℝ)/100)^2 := by
    nlinarith only [hgap,mul_nonneg (Nat.cast_nonneg (α := ℝ) z) (sub_nonneg.mpr hzR),hzR]
  have ha : |(d:ℝ)-2*z|<(z:ℝ)/100 := by
    by_contra! hn
    have hh := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(z:ℝ)/100) hn 2
    rw [sq_abs] at hh
    linarith only [hh,hgap']
  obtain ⟨hl,hu'⟩ := abs_lt.mp ha
  have hlo : 199*z≤100*d := by exact_mod_cast (show 199*(z:ℝ)≤100*d by linarith only [hl])
  have hhi : 10*d≤21*z := by exact_mod_cast (show 10*(d:ℝ)≤21*z by linarith only [hu',hzR])
  exact h4.not_nearCritical W S hcore hG hc le_rfl (P.binaryFirst_of_zero_firstExcess hx) hz hlo hhi

/-- The broad Frattini rank inequality forces a complement above 900000
near the upper endpoint, even before the quartic window is available. -/
private theorem complement_above_nine_hundred_thousand {m : ℕ} {G : FiniteGrp.{0}}
    (h : DeepOrdinaryThirdMiddleRankRemainder m G) (hG : Nat.card G=2^m) (hm : 3152202≤m) :
    900000≤m-Group.rank G := by
  by_contra! hz
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change z<900000 at hz
  have hpar : ParityMiddleRankRemainder m G := h.1.1
  have hmid := hpar.1.1.1.1.2.1
  have hmz : m≤6*z := by dsimp only [d,z]; omega
  have hdm : d≤m := by dsimp only [d]; omega
  have hdz : d+z=m := Nat.add_sub_of_le hdm
  have hd : 5*z≤3*d := by omega
  have hc : 3≤m := by omega
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  have ht : P.coreSize≤95 ∨ ¬P.layout.layerSize 2+4≤(P.coreSize-1).choose 2 := by
    by_contra! hh
    exact hpar.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,
      Or.inr ⟨S,hcore,hsecond,by omega,hh.2,Or.inl hd⟩⟩
  have hsplit := first_excess_split (P := P) hc
  have hr := layerSize_le_height P 2
  have hs := simsCore_sq_le_three_mul_of_triangular_complement (show 3072≤z by omega)
    (show P.layout.layerSize 2≤z by omega) ht
  have hs' : P.coreSize≤1700 := by
    by_contra! hbig
    have hh := Nat.pow_le_pow_left (show 1700≤P.coreSize by omega) 2
    omega
  have hg := hpar.1.rank_gap_lt W hdm hc le_rfl
  change ((d:ℝ)-2*z)^2<189*(m:ℝ)+27*P.coreSize*z at hg
  have h₁ : (452202:ℝ)≤(d:ℝ)-2*z := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (show 452202+2*z≤d by omega)
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
    linarith only [hh]
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤452202) h₁ 2
  have h₃ := (Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul hs' (show z≤900000 by omega))
  have h₄ : (m:ℝ)≤5400000 := by exact_mod_cast (show m≤5400000 by omega)
  push_cast only [Nat.cast_mul,Nat.cast_ofNat] at h₃
  nlinarith only [h₂,h₃,h₄,hg]

/-- The finite middle-rank count is empty from exponent 3152202. -/
theorem not_deepOrdinaryThird_of_million_endpoint {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hm : 3152202≤m) : ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  intro h
  let d := Group.rank G
  let z := m-d
  by_cases hz : 1048576≤z
  · exact not_deepOrdinaryThird_of_million_complement hG hz h
  have hz' : 900000≤z := complement_above_nine_hundred_thousand h hG hm
  have hdm : d≤m := by dsimp only [z] at hz'; omega
  have hdz : d+z=m := Nat.add_sub_of_le hdm
  have hg := h.finite_rank_sq_lt hG hz' (show 5*z≤3*d by omega)
  change ((d:ℝ)-2*z)^2<40*(z:ℝ) at hg
  have hy : (6477:ℝ)≤(d:ℝ)-2*z := by
    have hh := (Nat.cast_le (α := ℝ)).mpr (show 6477+2*z≤d by omega)
    push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
    linarith only [hh]
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤6477) hy 2
  have hzR : (z:ℝ)≤1048575 := by exact_mod_cast (show z≤1048575 by omega)
  nlinarith only [hg,hsq,hzR]

/-- The unconditional coefficient-nine power bound starts at threshold 3152203. -/
theorem powerUpperBound_million_endpoint : PowerUpperBound 3152203 9 := by
  apply powerUpperBound_of_nonabelian (C := 8) (by decide)
  apply nonabelianPowerBound_of_middleRank (C := 2) (by decide)
  apply nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family_from
    (M := 3152203) (C := 0) (by decide) (fun _ _ => False)
  · intro n hn
    simpa only [or_false] using gWith_simsLogProfile_le_higman hn
  · intro n hn _
    have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ (DeepOrdinaryThirdMiddleRankRemainder n G ∧ ¬ False)}=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,h,_⟩
      exact not_deepOrdinaryThird_of_million_endpoint hG (by omega) h
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero,zero_mul,le_refl]

/-- The remaining coefficient-seven rows have both a bounded rank complement
and a quadratic rank window wherever the ordered-site estimate applies. -/
def FiniteMillionMiddleRankRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let d := Group.rank G
  let z := m-d
  WedgeCoreHeightRemainder m G ∧ z<1048576 ∧
    (900000≤z → 5*z≤3*d → ((d:ℝ)-2*z)^2<40*(z:ℝ))

/-- The finite table and the stated ranks below exponent 3152202 suffice for threshold 56. -/
theorem powerUpperBound_56_sixteen_of_million_remainder (hU : TwoGroupCountsBelow 256)
    (h : ∀ n, 256≤n → n<3152202 → (gWith (FiniteMillionMiddleRankRemainder n) (2^n):ℝ)
      ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) : PowerUpperBound 56 16 := by
  apply powerUpperBound_56_sixteen_of_finite_binary hU
  intro n hn _
  have hdeep {G : FiniteGrp.{0}} (hr : AtMostOneExcessMiddleRankRemainder n G) :
      DeepOrdinaryThirdMiddleRankRemainder n G := hr.1.1.1.1.1.1.1.1
  by_cases hs : n<3152202
  · apply le_trans _ (h n hn hs)
    apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
    intro G hG hr
    exact ⟨hr.1,lt_of_not_ge (fun hz => not_deepOrdinaryThird_of_million_complement hG hz (hdeep hr)),
      (hdeep hr).finite_rank_sq_lt hG⟩
  · have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ AtMostOneExcessMiddleRankRemainder n G}=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,hr⟩
      exact not_deepOrdinaryThird_of_million_endpoint hG (by omega) (hdeep hr)
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero]
    positivity

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_million_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_million_endpoint

/-- info: 'Erdos1160.powerUpperBound_56_sixteen_of_million_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_56_sixteen_of_million_remainder
