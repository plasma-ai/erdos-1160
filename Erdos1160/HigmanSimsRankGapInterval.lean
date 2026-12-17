module

public import Erdos1160.HigmanSimsAbelianizationSquare
import all Erdos1160.HigmanSimsRankGapCutoff
import all Erdos1160.HigmanSimsFirstHeightBudget

/-! # The finite intrinsic remainder for the binary middle-rank estimate -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- Beyond the low-rank threshold, the actual rank lies within an explicit quartic window even when first-layer radices vary. -/
theorem ParityMiddleRankRemainder.quartic_gap {m : ℕ} {G : FiniteGrp.{0}} (h : ParityMiddleRankRemainder m G)
    (hG : Nat.card G = 2^m) (hm : 6291456 ≤ m) :
    let d := Group.rank G
    let z := m-d
    ((d:ℝ)-2*z)^4 < 4377*(z:ℝ)^3 := by
  intro d z
  have hmid := h.1.1.1.1.2.1
  have hmz : m ≤ 6*z := by dsimp only [d,z]; omega
  have hz : 1048576 ≤ z := by omega
  obtain ⟨_,P,_,_,_,hs,hg⟩ := parity_profile_constraints h hG hm
  change P.coreSize^2 ≤ 3*z at hs
  change ((d:ℝ)-2*z)^2 < 189*(m:ℝ)+27*P.coreSize*z at hg
  have hmR : (m:ℝ) ≤ 6*z := by exact_mod_cast hmz
  have h' : ((d:ℝ)-2*z)^2 < 1134*z+27*P.coreSize*z := by linarith only [hg,hmR]
  have hsq := pow_lt_pow_left₀ h' (sq_nonneg _) (by decide : 2 ≠ 0)
  have hsR : (P.coreSize:ℝ)^2 ≤ 3*z := by exact_mod_cast hs
  have hzR : (1048576:ℝ) ≤ z := by exact_mod_cast hz
  nlinarith only [hsq,sq_nonneg (1134*(z:ℝ)-27*P.coreSize*z),
    mul_le_mul_of_nonneg_right hsR (sq_nonneg (z:ℝ)),mul_le_mul_of_nonneg_right hzR (sq_nonneg (z:ℝ))]

/-- The logarithmic abelianization excess is at most half the least-core size plus thirty on an unpaid row. -/
theorem ParityMiddleRankRemainder.abelianization_excess_square {m : ℕ} {G : FiniteGrp.{0}} (h : ParityMiddleRankRemainder m G)
    (hG : Nat.card G = 2^m) (hm : 6291456 ≤ m) :
    let d := Group.rank G
    let z := m-d
    let x := (Nat.card (Abelianization G)).log2-d
    4*(x-30)^2 ≤ 3*z := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  intro d z x
  have hmid := h.1.1.1.1.2.1
  have hmz : m ≤ 6*z := by dsimp only [d,z]; omega
  have hz : 1048576 ≤ z := by omega
  have hd : d ≤ m := by dsimp only [z] at hz; omega
  have hc : 3 ≤ m := by omega
  have hrank : 5*z < 3*d := by
    by_contra! hn
    exact h.2 (Higman.hasSimsParityRankBudgetProfile_of_lowRank hG rfl hc hz hn)
  have hq := h.quartic_gap hG hm
  change ((d:ℝ)-2*z)^4 < 4377*(z:ℝ)^3 at hq
  have hzR : (1048576:ℝ) ≤ z := by exact_mod_cast hz
  have hup : (d:ℝ) ≤ 7/3*(z:ℝ) := by
    by_contra! hb
    have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (z:ℝ)/3)
      (show (z:ℝ)/3 ≤ d-2*z by linarith only [hb]) 4
    nlinarith only [hp,hq,mul_le_mul_of_nonneg_right hzR (show 0 ≤ (z:ℝ)^3 by positivity),
      show 0 ≤ (z:ℝ)^3 by positivity]
  have hdR : 5*(z:ℝ) < 3*d := by exact_mod_cast hrank
  have hdz : (d:ℝ)+z=m := by exact_mod_cast Nat.add_sub_of_le hd
  have hmR : (m:ℝ) ≤ 10/3*z := by linarith only [hup,hdz]
  have hmsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) hmR 2
  obtain ⟨_,P,W,_,_,hs,_⟩ := parity_profile_constraints h hG hm
  change P.coreSize^2 ≤ 3*z at hs
  have hh : x=P.firstExcess := by dsimp only [x]; rw [W.card_abelianization,Nat.log2_two_pow]; rfl
  have hsmall : 2*x < P.coreSize+60 := by
    by_contra! hpaid
    have hn := W.totalExponent_add_firstExcess_le hc
    let r := P.layout.layerSize 2
    let H := P.tailHeight
    let K := r*H+P.higherPairs
    let D := d.choose 2
    have hcost : P.totalExponent+x*D ≤ z*D+d*z+P.coreSize*K+H^2 := by
      rw [hh]
      exact ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans hn
    obtain ⟨hH,hK,_⟩ := Higman.height_pair_bounds (P := P) hc
    change H^2 ≤ z^2 at hH
    change 2*K ≤ z^2 at hK
    have hcostR := (Nat.cast_le (α := ℝ)).mpr hcost
    push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow] at hcostR
    have hDR : (z:ℝ)^2 ≤ D := by
      dsimp only [D]
      rw [Nat.cast_choose_two]
      have he : (z:ℝ) ≤ d := by linarith only [hdR,hzR]
      have he' : (2:ℝ)*z ≤ 3*(d-z) := by linarith only [hdR]
      nlinarith only [mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg (α := ℝ) z),
        mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ d-z by linarith only [he]),
        mul_le_mul_of_nonneg_right hzR (Nat.cast_nonneg (α := ℝ) z),hup,hzR]
    have hpriceR : (P.coreSize:ℝ)+60 ≤ 2*x := by exact_mod_cast hpaid
    have hprice := mul_le_mul hpriceR hDR (sq_nonneg (z:ℝ)) (by positivity)
    have hKR : 2*(K:ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast hK
    have hHR : (H:ℝ)^2 ≤ (z:ℝ)^2 := by exact_mod_cast hH
    have hbase : (z:ℝ)*D+(d:ℝ)*z ≤ (2/27:ℝ)*(m:ℝ)^3+(d:ℝ)*z/2 := by
      dsimp only [D]
      rw [Nat.cast_choose_two,← hdz]
      nlinarith only [mul_nonneg (sq_nonneg ((d:ℝ)-2*z)) (show 0 ≤ 4*(d:ℝ)+z by positivity)]
    have he : (P.totalExponent:ℝ) ≤ (2/27:ℝ)*m^3-(5/2)*m^2 := by
      nlinarith only [hbase,hprice,hcostR,hHR,hmsq,
        mul_le_mul_of_nonneg_left hKR (Nat.cast_nonneg (α := ℝ) P.coreSize),
        mul_le_mul_of_nonneg_right hup (Nat.cast_nonneg (α := ℝ) z),sq_nonneg (z:ℝ)]
    exact h.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,Or.inl he⟩
  have hle : 2*(x-30) ≤ P.coreSize := by omega
  nlinarith only [Nat.pow_le_pow_left hle 2,hs]

/-- Unpaid groups on the finite exponent interval have small rank complement and small abelianization.
At sufficiently large exponents their actual ranks also satisfy the quartic gap. -/
def FiniteParityMiddleRankRemainder (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let d := Group.rank G
  let z := n-d
  ParityMiddleRankRemainder n G ∧ z < 1000000000000 ∧
    (Nat.card (Abelianization G))^2 < 2^(n+d) ∧
    (6291456 ≤ n → ((d:ℝ)-2*z)^4 < 4377*(z:ℝ)^3 ∧
      4*((Nat.card (Abelianization G)).log2-d-30)^2 ≤ 3*z)

/-- Proving the single finite-interval count closes the middle-rank estimate with two pooled allowances. -/
theorem nonabelianMiddleRankPowerBound_of_finite_rank_gap {C : ℕ}
    (h : ∀ n, 256 ≤ n → n < 3007000000000 →
      (gWith (FiniteParityMiddleRankRemainder n) (2^n) : ℝ) ≤ C*(2:ℝ)^(higmanExponent (n+1)-n)) :
    NonabelianMiddleRankPowerBound 257 (C+2) := by
  apply nonabelianMiddleRankPowerBound_of_parity_remainder_from_257 (M := 257)
  intro n hn
  by_cases hcut : n < 3007000000000
  · apply le_trans _ (h n (by omega) hcut)
    exact_mod_cast (Higman.gWith_le_of_order_cover (n := 2^n) (P := ParityMiddleRankRemainder n)
      (Q := FiniteParityMiddleRankRemainder n) (fun G hG hR => by
        refine ⟨hR,?_,?_,fun hn' => ⟨hR.quartic_gap hG hn',hR.abelianization_excess_square hG hn'⟩⟩
        · exact lt_of_not_ge (fun hz => not_parityMiddleRankRemainder_of_rank_complement hG hz hR)
        · exact lt_of_not_ge (fun hA => hR.2 (hasSimsParityRankBudgetProfile_of_abelianization_square (by omega) hG hA))))
  · have he : {G : FiniteGrp.{0} | Nat.card G = 2^n ∧ ParityMiddleRankRemainder n G} = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨G,hG,hR⟩
      exact not_parityMiddleRankRemainder_of_rank_gap hG (by omega) hR
    simp only [gWith,he,Set.image_empty,Set.ncard_empty,Nat.cast_zero]
    positivity

/-- At cutoff 257 the seven remaining allowances give coefficient sixteen for the whole binary count. -/
theorem powerUpperBound_257_sixteen_of_finite_rank_gap
    (h : ∀ n, 256 ≤ n → n < 3007000000000 →
      (gWith (FiniteParityMiddleRankRemainder n) (2^n) : ℝ) ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) :
    PowerUpperBound 257 16 :=
  powerUpperBound_of_nonabelian (C := 15) (by decide) (nonabelianPowerBound_of_middleRank (C := 9) (by decide)
    (nonabelianMiddleRankPowerBound_of_finite_rank_gap h))

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_257_sixteen_of_finite_rank_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_257_sixteen_of_finite_rank_gap
