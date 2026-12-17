module

public import Erdos1160.HigmanSimsRankGapCutoff
import all Erdos1160.HigmanSimsFirstHeightBudget

/-! # Counting binary groups with large abelianization at arbitrary rank -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- Half the rank complement in the first ordinary layer leaves a cubic cost of at most one eighteenth. -/
theorem Higman.SimsOuterProfile.Witness.exponent_le_of_half_complement {m d c : ℕ} {G : Type} [Group G] [Finite G]
    {P : SimsOuterProfile m d c} (W : P.Witness G) (hc : 3 ≤ c) (hx : m-d ≤ 2*P.firstExcess) :
    (P.totalExponent : ℝ) ≤ (m:ℝ)^3/18 + (m:ℝ)^2/3 := by
  let z := m-d
  let x := P.firstExcess
  let u := z-x
  let r := P.layout.layerSize 2
  let s := P.coreSize
  let H := P.tailHeight
  let T := P.higherPairs
  let D := d.choose 2
  let K := r*H+T
  have hsplit := first_excess_split (P := P) hc
  have hr : r ≤ P.height 2 := layerSize_le_height P 2
  have hsum : d+x+P.height 2+H = m := hsplit
  have hxz : x+u = z := by dsimp [u,z]; omega
  have horder : r+H ≤ u := by dsimp [u,z]; omega
  have hu : 2*u ≤ z := by change z ≤ 2*x at hx; omega
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  have hs : s ≤ d := Nat.le_of_lt_succ P.2.2.1.isLt
  have ht := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp (simsHigherHeightPairs_le_half P.height c)
  change T*2 ≤ H^2 at ht
  have hK : 2*K ≤ u^2 := by
    dsimp only [K]
    nlinarith only [Nat.pow_le_pow_left horder 2,ht,Nat.zero_le (r^2)]
  have hKz : 8*K ≤ z^2 := by nlinarith only [hK,Nat.pow_le_pow_left hu 2]
  have hH : 4*H^2 ≤ z^2 := by
    have hf : 2*H ≤ z := by omega
    nlinarith only [Nat.pow_le_pow_left hf 2]
  have he := W.totalExponent_add_firstExcess_le hc
  change P.totalExponent+x*D+r^2+(d-s).choose 2*P.totalBreadth ≤ z*D+d*z+s*K+H^2 at he
  have hh : P.totalExponent ≤ u*D+d*z+d*K+H^2 := by
    nlinarith only [he,congrArg (· * D) hxz,Nat.mul_le_mul_right K hs,
      Nat.zero_le (r^2),Nat.zero_le ((d-s).choose 2*P.totalBreadth)]
  have hD : 2*(D:ℝ) ≤ (d:ℝ)^2 := by
    dsimp only [D]; rw [Nat.cast_choose_two]; nlinarith only [Nat.cast_nonneg (α := ℝ) d]
  have huR : 2*(u:ℝ) ≤ z := by exact_mod_cast hu
  have hUD := mul_le_mul huR hD (show 0 ≤ 2*(D:ℝ) by positivity) (Nat.cast_nonneg (α := ℝ) z)
  have h₁ : 27*(z:ℝ)*d^2 ≤ 4*(d+z:ℝ)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg ((d:ℝ)-2*z)) (show (0:ℝ)≤4*d+z by positivity)]
  have h₂ : 27*(d:ℝ)*z^2 ≤ 4*(d+z:ℝ)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg ((z:ℝ)-2*d)) (show (0:ℝ)≤4*z+d by positivity)]
  have hKR : 8*(K:ℝ) ≤ (z:ℝ)^2 := by exact_mod_cast hKz
  have hHR : 4*(H:ℝ)^2 ≤ (z:ℝ)^2 := by exact_mod_cast hH
  have hR := (Nat.cast_le (α := ℝ)).mpr hh
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at hR
  have hdR : (m:ℝ) = (d:ℝ)+z := by exact_mod_cast hdz.symm
  rw [hdR]
  nlinarith only [hR,hUD,h₁,h₂,mul_le_mul_of_nonneg_left hKR (Nat.cast_nonneg (α := ℝ) d),
    hHR,sq_nonneg (2*(d:ℝ)-z)]

/-- The square of the abelianization order detects a counted Sims family without a rank-window assumption. -/
theorem hasSimsParityRankBudgetProfile_of_abelianization_square {m : ℕ} {G : FiniteGrp.{0}}
    (hm : 153 ≤ m) (hG : Nat.card G = 2^m)
    (hA : 2^(m+Group.rank G) ≤ (Nat.card (Abelianization G))^2) : HasSimsParityRankBudgetProfile m G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  obtain ⟨_,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,_,_,_,_⟩ := C.exists_outerProfile hG rfl (C.weight_le_of_card hG)
  rw [W.card_abelianization,← pow_mul] at hA
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hA
  have hc : 3 ≤ m := by omega
  have hs := first_excess_split (P := P) hc
  have hd : d ≤ m := by dsimp [d]; omega
  have hx : m-d ≤ 2*P.firstExcess := by change m-d ≤ 2*(P.height 1-d); dsimp only [d]; omega
  have he := W.exponent_le_of_half_complement hc hx
  refine ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,Or.inl ?_⟩
  have hmR : (153:ℝ) ≤ m := by exact_mod_cast hm
  nlinarith only [he,mul_le_mul_of_nonneg_right hmR (sq_nonneg (m:ℝ))]

/-- All large-abelianization groups together use one effective Higman allowance from exponent 153. -/
theorem gWith_abelianization_square_le_higman {m : ℕ} (hm : 153 ≤ m) :
    (gWith (fun G => 2^(m+Group.rank G) ≤ (Nat.card (Abelianization G))^2) (2^m) : ℝ) ≤
      (2:ℝ)^(higmanExponent (m+1)-m) := by
  apply le_trans _ (gWith_simsParityRankBudgetProfile_le_higman (by omega : 100 ≤ m))
  exact_mod_cast (Higman.gWith_le_of_order_cover (fun G hG hA =>
    hasSimsParityRankBudgetProfile_of_abelianization_square hm hG hA))

end Erdos1160

/-- info: 'Erdos1160.gWith_abelianization_square_le_higman' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_abelianization_square_le_higman
