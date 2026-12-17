module

public import Erdos1160.HigmanSimsOrdinaryThirdRemainder
import all Erdos1160.HigmanSimsBinaryOrdinaryChain
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsShallowLeastCore
import all Erdos1160.HigmanSimsCommonFirstDepth

/-! # Count ordinary third subgroups using the rank of the second factor -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup CyclicChartAttachment

private theorem two_excess_base_with_linear {m d z E : ℝ} (hm : 256 ≤ m) (hd : 0 ≤ d) (hz : 0 ≤ z) (he : d+z=m)
    (hE : E+d*(d-1) ≤ z*(d*(d-1)/2)+d*z+m) : E ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
  let y := d-2*z
  have hY : 3*m+y=m+3*d := by dsimp [y]; linarith only [he]
  have h₁ : (2/27:ℝ)*m^3-z*d^2/2 = (m+3*d)*y^2/54 := by rw [← he]; dsimp [y]; ring
  have h₂ : d^2-d*z/2 = m^2/3+m*y/2+y^2/6 := by rw [← he]; dsimp [y]; ring
  have hlow : -(27/16)*m ≤ (m+3*d)*y^2/54+m*y/2 := by
    by_cases h : y ≤ -27
    · have hmul := mul_nonneg_of_nonpos_of_nonpos (show y+27 ≤ 0 by linarith only [h]) (show y ≤ 0 by linarith only [h])
      nlinarith only [mul_nonneg (show 0≤m by linarith only [hm]) hmul,mul_nonneg hd (sq_nonneg y),hm]
    · have hcoef : 2*m ≤ m+3*d := by linarith only [h,hY,hm]
      nlinarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg y),
        mul_nonneg (show 0 ≤ m by linarith only [hm]) (sq_nonneg (4*y+27))]
  nlinarith only [hE,h₁,h₂,hlow,sq_nonneg y,he,hz,hm,
    mul_le_mul_of_nonneg_right hm (show 0 ≤ m by linarith only [hm])]

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type} [Group G] [Finite G]

private theorem SimsOuterProfile.Witness.higherPairs_zero_of_class_three (W : P.Witness G)
    (hG : Nat.card G=2^m) (hc : 3 ≤ c) (hfour : (⊤ : Subgroup G).lowerCentralSeries 3=⊥) :
    P.higherPairs=0 := by
  have h := W.card_weight_step 2
  change Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) =
    2^P.height 3 * Nat.card ((⊤ : Subgroup G).lowerCentralSeries 3) at h
  rw [W.card_ordinary_third hG hc,hfour,Subgroup.card_bot,mul_one] at h
  have he := Nat.pow_right_injective (by decide : 1<2) h
  have hf := split_heights (h := P.height) hc
  change P.tailHeight=P.height 3+∑ i ∈ Finset.Icc 4 c, P.height i at hf
  have hzero : (∑ i ∈ Finset.Icc 4 c, P.height i)=0 := by omega
  apply Finset.sum_eq_zero
  intro i hi
  have hle : (∑ j ∈ Finset.Ioc i c, P.height j) ≤ ∑ j ∈ Finset.Icc 4 c, P.height j := by
    apply Finset.sum_le_sum_of_subset
    intro j hj
    have := (Finset.mem_Icc.mp hi).1
    have := Finset.mem_Ioc.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  rw [Nat.eq_zero_of_le_zero (hle.trans hzero.le),Nat.mul_zero]

/-- A third subgroup of order two, a central third subgroup, or unrestricted higher weights
give respective upper bounds on the higher mixed pairs in the ordinary chart. -/
def OrdinaryThirdPairBound (z r H K : ℕ) (G : Type) [Group G] : Prop :=
  z*H ≤ K ∨ ((H ≤ 1 ∨ (⊤ : Subgroup G).lowerCentralSeries 3=⊥) ∧ r*H ≤ K)

/-- A prescribed second-factor rank bounds the flag length. The third-group height then
forces enough total breadth to subtract at least its share of the outside first pairs. -/
theorem SimsOuterProfile.Witness.exponent_le_of_third_breadth [Group.IsNilpotent G] (W : P.Witness G)
    (hm : 256 ≤ m) (hG : Nat.card G=2^m) (hc : 3 ≤ c) (K : ℕ)
    (hflag : P.coreSize ≤ P.layout.layerSize 2+1)
    (hpair : OrdinaryThirdPairBound (m-d) (P.layout.layerSize 2) P.tailHeight K G)
    (hpaid :
      let r := P.layout.layerSize 2
      let H := P.tailHeight
      let u := r+1
      u*(2*d.choose 2+u*K+H^2) ≤ u*(m+P.firstExcess*d.choose 2+r^2)+(d-u).choose 2*H) :
    (P.totalExponent:ℝ) ≤ simsLogProfileBudget m := by
  let r := P.layout.layerSize 2
  let u := r+1
  let H := P.tailHeight
  let D := d.choose 2
  let Q := (d-P.coreSize).choose 2
  let z := m-d
  have hbase := W.totalExponent_add_firstExcess_le hc
  change P.totalExponent+P.firstExcess*D+r^2+Q*P.totalBreadth ≤
    z*D+d*z+P.coreSize*(r*H+P.higherPairs)+H^2 at hbase
  have hK : r*H+P.higherPairs ≤ K := by
    rcases hpair with h | ⟨h,h'⟩
    · exact (height_pair_bounds (P := P) hc).2.2.trans h
    · have he : P.higherPairs=0 := by
        rcases h with h | h
        · have ht := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp (simsHigherHeightPairs_le_half P.height c)
          change P.higherPairs*2 ≤ P.tailHeight^2 at ht
          have hs : P.tailHeight^2 ≤ 1 := (Nat.pow_le_pow_left h 2).trans_eq (by decide)
          omega
        · exact W.higherPairs_zero_of_class_three hG hc h
      simpa only [he,Nat.add_zero] using (show r*H+0 ≤ K by simpa only [Nat.add_zero] using h')
  have hHB : H ≤ u*P.totalBreadth := by
    have hh := Finset.sum_le_sum (fun i (hi : i ∈ Finset.Ico 2 c) => W.successor_le_breadth hi)
    rw [← Finset.mul_sum, Finset.sum_Ico_add'] at hh
    apply le_trans _ (Nat.mul_le_mul_right P.totalBreadth hflag)
    simpa only [H,SimsOuterProfile.tailHeight,SimsOuterProfile.totalBreadth,Nat.reduceAdd,
      Finset.Ico_add_one_right_eq_Icc] using hh
  have hQ : (d-u).choose 2 ≤ Q := Nat.choose_le_choose _ (Nat.sub_le_sub_left hflag d)
  have hcost : 2*D+P.coreSize*(r*H+P.higherPairs)+H^2 ≤ m+P.firstExcess*D+r^2+Q*P.totalBreadth := by
    apply Nat.le_of_mul_le_mul_left (c := u) (hc := Nat.succ_pos r)
    have hs := Nat.mul_le_mul_left u (Nat.mul_le_mul hflag hK)
    change u*(P.coreSize*(r*H+P.higherPairs)) ≤ u*(u*K) at hs
    have hb := Nat.mul_le_mul hQ hHB
    change u*(2*D+u*K+H^2) ≤ u*(m+P.firstExcess*D+r^2)+(d-u).choose 2*H at hpaid
    nlinarith only [hs,hb,hpaid]
  have he : P.totalExponent+2*D ≤ z*D+d*z+m := by omega
  have hR := (Nat.cast_le (α := ℝ)).mpr he
  dsimp only [D] at hR
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_choose_two] at hR
  have hsplit := first_excess_split (P := P) hc
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  apply two_excess_base_with_linear (z := (z:ℝ)) (d := (d:ℝ)) (by exact_mod_cast hm)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hdz)
  linarith only [hR]

end Erdos1160.Higman
