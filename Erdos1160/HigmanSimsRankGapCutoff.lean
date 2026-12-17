module

public import Erdos1160.HigmanSimsPowerUpperBound
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.RefinedBounds

/-! # The rank complement in the effective binary group count -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

private theorem parity_profile_constraints {m : ℕ} {G : FiniteGrp.{0}} (h : ParityMiddleRankRemainder m G)
    (hG : Nat.card G = 2 ^ m) (hm : 6291456 ≤ m) :
    let d := Group.rank G
    let z := m-d
    ∃ (S : SimsPrescribedFirstSecond G) (P : SimsOuterProfile m d m) (_W : P.Witness G),
      P.coreSize = S.flag.length ∧ (P.coreSize ≤ 95 ∨ ¬ P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2) ∧
      P.coreSize^2 ≤ 3*z ∧ ((d:ℝ)-2*z)^2 < 189*(m:ℝ)+27*P.coreSize*z := by
  intro d z
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  have hmid := h.1.1.1.1.2.1
  have hmz : m ≤ 6*z := by dsimp only [d,z]; omega
  have hz : 1048576 ≤ z := by omega
  have hc : 3 ≤ m := by omega
  have hd : d ≤ m := by dsimp only [z] at hz; omega
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,h₂,_⟩ := C.exists_parityRankProfile S hG rfl (C.weight_le_of_card hG)
  have hrank : 5*z < 3*d := by
    by_contra! hn
    exact h.2 (hasSimsParityRankBudgetProfile_of_lowRank hG rfl hc hz hn)
  have htri : P.coreSize ≤ 95 ∨ ¬ P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2 := by
    by_contra! hn
    exact h.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,Or.inr ⟨S,hcore,h₂,by omega,hn.2,Or.inl hrank.le⟩⟩
  have hr : P.layout.layerSize 2 ≤ z := by
    have hsplit := first_excess_split (P := P) hc
    have hr := layerSize_le_height P 2
    dsimp only [d,z]; omega
  exact ⟨S,P,W,hcore,htri,simsCore_sq_le_three_mul_of_triangular_complement (by omega) hr htri,
    h.1.rank_gap_lt W hd hc le_rfl⟩

/-- The actual complement of the generating rank controls the threshold of the breadth estimates. -/
theorem not_parityMiddleRankRemainder_of_rank_complement {m : ℕ} {G : FiniteGrp.{0}} (hG : Nat.card G = 2^m)
    (hz : 1000000000000 ≤ m-Group.rank G) : ¬ ParityMiddleRankRemainder m G := by
  intro h
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change 1000000000000 ≤ z at hz
  have hmid := h.1.1.1.1.2.1
  have hmz : m ≤ 6*z := by dsimp only [d,z]; omega
  have hzm : z ≤ m := Nat.sub_le ..
  have hd : d ≤ m := by dsimp only [z] at hz; omega
  have hc : 3 ≤ m := by omega
  obtain ⟨S,P,W,hcore,htri,hs,hg⟩ := parity_profile_constraints h hG (by omega)
  change P.coreSize^2 ≤ 3*z at hs
  change ((d:ℝ)-2*z)^2 < 189*(m:ℝ)+27*P.coreSize*z at hg
  have hsmall : 500000*P.coreSize ≤ z := by
    by_cases he : P.coreSize ≤ 1500000
    · omega
    · have hprod := Nat.mul_le_mul_right P.coreSize (by omega : 1500000 ≤ P.coreSize)
      nlinarith only [hs,hprod]
  have hsr : 500000*(P.coreSize:ℝ) ≤ z := by exact_mod_cast hsmall
  have hmr : (m:ℝ) ≤ 6*z := by exact_mod_cast hmz
  have hzr : (1000000000000:ℝ) ≤ z := by exact_mod_cast hz
  have hmargin : ((d:ℝ)-2*z)^2 < ((z:ℝ)/100)^2 := by
    nlinarith only [hg,hmr,mul_le_mul_of_nonneg_right hsr (Nat.cast_nonneg (α := ℝ) z),
      mul_nonneg (sub_nonneg.mpr hzr) (Nat.cast_nonneg (α := ℝ) z)]
  have hdist : |(d:ℝ)-2*z| < (z:ℝ)/100 := by
    by_contra! hb
    have hpow := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (z:ℝ)/100) hb 2
    rw [sq_abs] at hpow
    linarith only [hmargin,hpow]
  obtain ⟨ha,hb⟩ := abs_lt.mp hdist
  have hlo : 199*z ≤ 100*d := by exact_mod_cast (show 199*(z:ℝ) ≤ 100*d by linarith only [ha])
  have hhi : 100*d ≤ 201*z := by exact_mod_cast (show 100*(d:ℝ) ≤ 201*z by linarith only [hb])
  have hpos := h.1.1.lt_card_abelianization hG (by omega)
  rw [W.card_abelianization] at hpos
  have hheight : d < P.height 1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp hpos
  have hx : 1 ≤ P.firstExcess := by change 1 ≤ P.height 1-d; omega
  by_cases hlarge : 37 ≤ P.totalBreadth
  · have he := W.positiveExcess_exponent_le_of_highBreadth hx hc hz hlo hhi htri hlarge
    exact h.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,Or.inl he⟩
  have hx₂ : 2 ≤ P.firstExcess := by
    by_contra! hone
    have hgt := h.1.singleExcess_breadth_gt W S hcore hG rfl hc le_rfl (by omega) hz hlo (by omega)
    omega
  have hwin : SimsFirstHeightWindow P := by
    by_cases hzero : P.totalBreadth=0
    · exact W.firstHeightWindow_of_zeroBreadth_twoExcess hG rfl hc hz hlo hhi hx₂ hzero
    · exact W.firstHeightWindow_of_multipleExcess_smallBreadth hx₂ hc hz hlo (by omega) (by omega) (by omega) htri
  exact h.1.1.1.2.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨d,m,P,⟨W⟩,le_rfl,hwin⟩))))

/-- The rank gap forces a large complement from a smaller unconditional exponent threshold. -/
theorem not_parityMiddleRankRemainder_of_rank_gap {m : ℕ} {G : FiniteGrp.{0}} (hG : Nat.card G = 2^m)
    (hm : 3007000000000 ≤ m) : ¬ ParityMiddleRankRemainder m G := by
  intro h
  apply not_parityMiddleRankRemainder_of_rank_complement hG _ h
  let d := Group.rank G
  let z := m-d
  change 1000000000000 ≤ z
  by_contra! hz
  have hmid := h.1.1.1.1.2.1
  have hmz : m ≤ 6*z := by dsimp only [z,d]; omega
  have hd : d ≤ m := by dsimp only [z] at hmz; omega
  have he : d+z=m := Nat.add_sub_of_le hd
  obtain ⟨_,P,_,_,_,hs,hg⟩ := parity_profile_constraints h hG (by omega)
  change P.coreSize^2 ≤ 3*z at hs
  change ((d:ℝ)-2*z)^2 < 189*(m:ℝ)+27*P.coreSize*z at hg
  have hsmax : P.coreSize ≤ 1732051 := by
    by_contra! hb
    have hh := Nat.pow_le_pow_left hb 2
    nlinarith only [hs,hz,hh]
  have hsz := Nat.mul_le_mul hsmax hz.le
  have hsize : (P.coreSize:ℝ)*z ≤ 1732051*1000000000000 := by exact_mod_cast hsz
  have h₁ : (m:ℝ) ≤ 6000000000000 := by exact_mod_cast (show m ≤ 6000000000000 by omega)
  have h₂ : (7000000000:ℝ) + 2*z ≤ d := by exact_mod_cast (show 7000000000 + 2*z ≤ d by omega)
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 7000000000) (le_sub_iff_add_le.mpr h₂) 2
  nlinarith only [hsize,h₁,hg,hh]

/-- The two pooled counts apply from exponent 256, with the actual parity remainder kept as the sole hypothesis. -/
theorem nonabelianMiddleRankPowerBound_of_parity_remainder_from_257 {M C : ℕ}
    (h : ∀ n, M≤n+1 → (gWith (ParityMiddleRankRemainder n) (2^n) : ℝ) ≤
      C*(2:ℝ)^(higmanExponent (n+1)-n)) :
    NonabelianMiddleRankPowerBound (max 257 M) (C+2) := by
  let O (n : ℕ) (G : FiniteGrp.{0}) :=
    HasSimsOrderedMixedProfile n G ∨ HasSimsFirstHeightProfile n G ∨ HasSimsRawBreadthPairs n G ∨
    HasSimsTerminalProjectionWindow n G ∨ HasSimsCommonFirstDepth n G ∨ HasSimsHighProjectionDepth n G
  let B (n : ℕ) (G : FiniteGrp.{0}) :=
    (HasSimsSmallCoreUnitTailProfile n G ∨ HasSimsSmallCoreLongDoubleFourth n G) ∨
      HasSimsFourthHeightAtFour n G ∨ O n G
  refine nonabelianMiddleRankPowerBound_of_two_counted_families HasSimsParityRankBudgetProfile B
    (fun n hn => gWith_simsParityRankBudgetProfile_le_higman (by omega : 100 ≤ n)) ?_ ?_
  · intro n hn
    apply gWith_simsSmallCoreTails_or_family_le_higman_of_double (by omega : 16 ≤ n)
      (fun G => HasSimsFourthHeightAtFour n G ∨ O n G)
    have hc := gWith_le_add_of_cover (2^n) (P := fun G => HasSimsFourthHeightAtFour n G ∨ O n G)
      (Q := HasSimsFourthHeightAtFour n) (R := O n) (fun _ hG => hG)
    calc
      _ ≤ (gWith (HasSimsFourthHeightAtFour n) (2^n) : ℝ)+gWith (O n) (2^n) := by exact_mod_cast hc
      _ ≤ _ := (add_le_add (gWith_simsFourthHeightAtFour_le_higman n)
        (gWith_simsOrderedSites_or_firstHeight_or_mixedDepth_le_higman n)).trans_eq (by ring)
  · intro n hn
    refine le_trans ?_ (h n (by omega))
    apply (Nat.cast_le (α := ℝ)).mpr (gWith_le_of_order_cover ?_)
    rintro G hG ⟨hmid,ha,hb⟩
    have hF : ¬ HasSimsFrattiniRankBudgetProfile n G := fun hp => ha (hp.parity hG)
    have hprev : ¬ HasSimsRankBudgetProfile n G := fun hp => hF (hp.frattini hG)
    exact ⟨⟨⟨⟨hmid,fun hold => hprev (hasSimsRankBudgetProfile_of_offCritical_or_variableWedge hG hold),hb⟩,
      hprev⟩,hF⟩,ha⟩

/-- The rank-gap cutoff gives the same two middle-rank allowances for every exponent from the stated threshold. -/
theorem nonabelianMiddleRankPowerBound_rank_gap : NonabelianMiddleRankPowerBound 3007000000001 2 := by
  apply nonabelianMiddleRankPowerBound_of_parity_remainder_from_257 (M := 3007000000001) (C := 0)
  intro n hn
  have hempty : {G : FiniteGrp.{0} | Nat.card G = 2^n ∧ ParityMiddleRankRemainder n G} = ∅ := by
    apply Set.not_nonempty_iff_eq_empty.mp
    rintro ⟨G,hG,hR⟩
    exact not_parityMiddleRankRemainder_of_rank_gap hG (by omega) hR
  simp only [gWith,hempty,Set.image_empty,Set.ncard_empty,Nat.cast_zero,zero_mul,le_refl]

/-- The full binary count satisfies coefficient nine above the rank-gap cutoff. -/
theorem powerUpperBound_rank_gap : PowerUpperBound 3007000000001 9 :=
  powerUpperBound_of_nonabelian (C := 8) (by decide) (nonabelianPowerBound_of_middleRank (C := 2) (by decide)
    nonabelianMiddleRankPowerBound_rank_gap)

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_rank_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_rank_gap
