module

public import Erdos1160.HigmanSimsSingleExcessPower56
import all Erdos1160.HigmanSimsSingleExcessFiniteRemainder
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsShallowLeastCore
import all Erdos1160.RefinedBounds

/-! # The finite binary-first-layer count on the two sides of the critical rank -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- Outside the one-percent band, every surviving least-core chart pays its raw
logarithmic budget. No assumption on the first ordinary radices is needed. -/
theorem Higman.SimsOuterProfile.Witness.finite_rank_square_or_off_band_log {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (hc : 3≤c) (hz : 900000≤m-d) (hd : 5*(m-d)≤3*d) (hhi : d≤5*(m-d))
    (hfar : (40:ℝ)*(m-d:ℕ)≤((d:ℝ)-2*(m-d:ℕ))^2 ∨
      100*d≤199*(m-d) ∨ 201*(m-d)≤100*d)
    (htri : P.coreSize≤95 ∨ ¬P.layout.layerSize 2+4≤(P.coreSize-1).choose 2) :
    (P.totalExponent:ℝ)≤simsLogProfileBudget m := by
  let z := m-d
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let T := P.higherPairs
  let B := P.totalBreadth
  let F := Nat.card P.sites.Mixed
  let Q := (d-s).choose 2
  have hsplit := first_excess_split (P := P) hc
  change d+P.firstExcess+P.height 2+H=m at hsplit
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  have hr : r≤P.height 2 := layerSize_le_height P 2
  have hRH : r+H≤z := by omega
  have hs := simsCore_sq_le_three_mul_of_triangular_complement (show 3072≤z by omega)
    (show r≤z by omega) htri
  have hzR : (900000:ℝ)≤z := by exact_mod_cast hz
  have hsz := finite_core_fraction_five_hundred hzR (Nat.cast_nonneg (α := ℝ) s) (by exact_mod_cast hs)
  have hsd : s≤d := Nat.le_of_lt_succ P.2.2.1.isLt
  have hq : (27/20:ℝ)*(z:ℝ)^2≤Q := by
    dsimp only [Q]
    rw [Nat.cast_choose_two,Nat.cast_sub hsd]
    exact finite_outside_pairs_of_core_fraction hzR hsz (by exact_mod_cast hd)
  have hord := W.ordered_mixed_cost_from_nine_hundred_thousand hc hz hRH htri
  change ((F*H+s*T:ℕ):ℝ)≤(27/20:ℝ)*(z:ℝ)^2*B at hord
  push_cast only [Nat.cast_mul,Nat.cast_add] at hord
  have hr₀ := W.totalExponent_add_firstExcess_le_ordered hc
  change P.totalExponent+P.firstExcess*d.choose 2+r^2+Q*B≤z*d.choose 2+d*z+F*H+s*T+H^2 at hr₀
  have hnat : P.totalExponent+Q*B≤z*d.choose 2+d*z+F*H+s*T+H^2 := by omega
  have hR := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two] at hR
  have hHz := (Nat.cast_le (α := ℝ)).mpr (show H≤z by omega)
  have hE : (P.totalExponent:ℝ)≤(z:ℝ)*((d:ℝ)*(d-1)/2)+d*z+z^2 := by
    nlinarith only [hR,hord,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) B),
      pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) H) hHz 2]
  rcases hfar with hfar | hfar
  · exact finite_log_of_rank_square (Nat.cast_nonneg z) (by exact_mod_cast hd) (by exact_mod_cast hhi)
      (by exact_mod_cast hdz) hfar hE
  have hgap : (100:ℝ)*d≤199*z ∨ (201:ℝ)*z≤100*d := by
    rcases hfar with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  exact finite_log_off_band hzR (by exact_mod_cast hd) (by exact_mod_cast hhi)
    (by exact_mod_cast hdz) hgap hE

/-- The off-critical logarithmic budget above the four-million complement. -/
theorem Higman.SimsOuterProfile.Witness.finite_offcritical_log {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G] (W : P.Witness G)
    (hc : 3≤c) (hz : 4000000≤m-d) (hd : 5*(m-d)≤3*d) (hhi : d≤5*(m-d))
    (hfar : 100*d≤199*(m-d) ∨ 201*(m-d)≤100*d)
    (htri : P.coreSize≤95 ∨ ¬P.layout.layerSize 2+4≤(P.coreSize-1).choose 2) :
    (P.totalExponent:ℝ)≤simsLogProfileBudget m :=
  W.finite_rank_square_or_off_band_log hc (by omega) hd hhi (Or.inr hfar) htri

/-- Both rank sides exclude the last possible binary abelianization. -/
theorem not_deepOrdinaryThird_of_finite_binary {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hm : 12727508≤m) : ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  intro h
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  have hz : 4000000≤z := h.complement_from (by omega) (Z := 3999999) (Y := 727511) hm (by decide)
  have hp : ParityMiddleRankRemainder m G := h.1.1
  have h4 : FourthHeightMiddleRankRemainder m G := hp.1.1.1
  have hmid := h4.1.2.1
  have hhi : d≤5*z := by dsimp only [d,z]; omega
  have hd : 5*z<3*d := by
    by_contra! hlow
    exact hp.2 (hasSimsParityRankBudgetProfile_of_lowRank hG rfl (by omega) (by change 1048576≤z; omega) hlow)
  have hA := h.binary_abelianization hG hm
  have hc : 3≤m := by omega
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  rw [W.card_abelianization,Nat.log2_two_pow] at hA
  have hx : P.firstExcess=0 := by change P.height 1-d=0; change P.height 1=d at hA; omega
  have h₁ := P.binaryFirst_of_zero_firstExcess hx
  by_cases hnear : 199*z≤100*d ∧ 10*d≤21*z
  · exact h4.not_nearCritical W S hcore hG hc le_rfl h₁ (by change 1048576≤z; omega) hnear.1 hnear.2
  have hdm : d≤m := by dsimp only [z] at hz; omega
  have ht : P.coreSize≤95 ∨ ¬P.layout.layerSize 2+4≤(P.coreSize-1).choose 2 := by
    by_contra! hh
    exact hp.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,
      Or.inr ⟨S,hcore,hsecond,by omega,hh.2,Or.inl hd.le⟩⟩
  have hfar : 100*d≤199*z ∨ 201*z≤100*d := by omega
  have he := W.finite_offcritical_log hc hz hd.le hhi hfar ht
  exact h.2.1 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,he⟩⟩

/-- The unrestricted count of groups of binary order has coefficient nine from this threshold. -/
theorem powerUpperBound_finite_binary : PowerUpperBound 12727509 9 := by
  apply powerUpperBound_of_nonabelian (C := 8) (by decide)
  apply nonabelianPowerBound_of_middleRank (C := 2) (by decide)
  apply nonabelianMiddleRankPowerBound_of_deep_ordinary_third_and_family_from
    (M := 12727509) (C := 0) (by decide) (fun _ _ => False)
  · intro n hn
    simpa only [or_false] using gWith_simsLogProfile_le_higman hn
  · intro n hn _
    have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ (DeepOrdinaryThirdMiddleRankRemainder n G ∧ ¬ False)}=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,h,_⟩
      exact not_deepOrdinaryThird_of_finite_binary hG (by omega) h
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero,zero_mul,le_refl]

/-- The remaining seven-allowance census ends immediately before the unconditional binary cutoff. -/
theorem powerUpperBound_56_sixteen_of_finite_binary (hU : TwoGroupCountsBelow 256)
    (h : ∀ n, 256≤n → n<12727508 →
      (gWith (AtMostOneExcessMiddleRankRemainder n) (2^n):ℝ)
        ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) : PowerUpperBound 56 16 := by
  apply powerUpperBound_56_sixteen_of_single_excess_finite hU
  intro n hn _
  by_cases hs : n<12727508
  · apply le_trans _ (h n hn hs)
    apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
    exact fun _ _ hr => hr.1
  · have he : {G : FiniteGrp.{0} | Nat.card G=2^n ∧ (AtMostOneExcessMiddleRankRemainder n G ∧
        (12727508≤n → (Nat.card (Abelianization G)).log2=Group.rank G))}=∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,hr,_⟩
      exact not_deepOrdinaryThird_of_finite_binary hG (by omega) hr.1.1.1.1.1.1.1.1
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero]
    positivity

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_finite_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_finite_binary

/-- info: 'Erdos1160.powerUpperBound_56_sixteen_of_finite_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_56_sixteen_of_finite_binary
