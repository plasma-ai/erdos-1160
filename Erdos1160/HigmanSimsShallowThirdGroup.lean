module

public import Erdos1160.HigmanSimsLogProfileBudget
import all Erdos1160.HigmanSimsBinaryOrdinaryChain
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsSingleExcessBreadthBudget

/-! # The ordinary third lower-central subgroup in the binary count -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup CyclicChartAttachment

private theorem two_excess_base_le {m d z E : ℝ} (hm : 256 ≤ m) (hd : 0 ≤ d) (hz : 0 ≤ z) (he : d+z=m)
    (hE : E+d*(d-1) ≤ z*(d*(d-1)/2)+d*z) : E ≤ (2/27:ℝ)*m^3-(8/25:ℝ)*m^2 := by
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

/-- The total height above weight two records the order of the actual third lower-central subgroup. -/
theorem SimsOuterProfile.Witness.card_ordinary_third {m d c : ℕ} {G : Type} [Group G] [Finite G]
    {P : SimsOuterProfile m d c} (W : P.Witness G) (hG : Nat.card G = 2^m) (hc : 3 ≤ c) :
    Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2) = 2^P.tailHeight := by
  have hbase := W.card_weight_step 0
  change Nat.card (⊤ : Subgroup G) = 2^(P.height 1)*Nat.card (simsWeightSubgroup G 2) at hbase
  rw [Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv,hG,W.card_weight_step 1,← mul_assoc,← pow_add] at hbase
  have hsum := sum_simsRadixProfileHeight P.1 P.2.1
  rw [split_heights (by omega : 1 ≤ c),split_heights (by omega : 2 ≤ c)] at hsum
  change P.height 1+(P.height 2+P.tailHeight)=m at hsum
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^(P.height 1+P.height 2))
  exact hbase.symm.trans (by rw [← pow_add]; congr 1; omega)

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type} [Group G] [Finite G]

/-- Two excess abelianization bits pay the base chart. Further bits pay for positive third-group height. -/
theorem SimsOuterProfile.Witness.exponent_le_of_ordinary_third_cost (W : P.Witness G)
    (hm : 256 ≤ m) (hc : 3 ≤ c)
    (hpaid : 2*d.choose 2+(d+1)*(m-d)*P.tailHeight ≤ P.firstExcess*d.choose 2) :
    (P.totalExponent:ℝ) ≤ simsLogProfileBudget m := by
  let z := m-d
  let H := P.tailHeight
  let K := P.layout.layerSize 2*H+P.higherPairs
  let D := d.choose 2
  have hs : P.coreSize ≤ d := Nat.le_of_lt_succ P.2.2.1.isLt
  have htotal := W.totalExponent_add_firstExcess_le hc
  have hsp := first_excess_split (P := P) hc
  have hz : H ≤ z := by dsimp [H,z]; omega
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  have hK : K ≤ z*H := (height_pair_bounds (P := P) hc).2.2
  have hX : P.totalExponent+P.firstExcess*D ≤ z*D+d*z+P.coreSize*K+H^2 :=
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans htotal
  change 2*D+(d+1)*z*H ≤ P.firstExcess*D at hpaid
  have he : P.totalExponent+2*D ≤ z*D+d*z := by
    nlinarith only [hpaid,hX,Nat.mul_le_mul hs hK,Nat.mul_le_mul_right H hz]
  have hR := (Nat.cast_le (α := ℝ)).mpr he
  dsimp only [D] at hR
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_choose_two] at hR
  apply two_excess_base_le (z := (z:ℝ)) (d := (d:ℝ)) (by exact_mod_cast hm)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hdz)
  linarith only [hR]

/-- Noncentral squares force at least two excess bits if the ordinary third subgroup vanishes. -/
theorem SimsOuterProfile.Witness.two_le_firstExcess_of_class_two [Group.IsNilpotent G] (W : P.Witness G)
    (hG : Nat.card G=2^m) (hd : Group.rank G=d)
    (hbot : (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥)
    (hnc : ¬ exponentTwoLayer (⊤ : Subgroup G) ≤ Subgroup.center G) : 2 ≤ P.firstExcess := by
  by_contra! hsmall
  have h₂ (j : Fin (P.layout.layerSize 2)) : P.radixExponent 2 j=1 := by
    by_cases h : P.firstExcess=1
    · exact W.radix_one_of_single_firstExcess hG hd h (by decide : 2 ≤ 2) j
    · have hu := W.second_radix_le_firstExcess_succ hG hd j
      have hl := P.1.one_le_blocksFun (P.layout.locate 2 j)
      change 1 ≤ P.radixExponent 2 j at hl
      omega
  let R := simsWeightSubgroup G 2
  have hcent : R ≤ Subgroup.center G := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hbot
  have hsq (x : G) (hx : x ∈ R) : x^2=1 := by
    let a : R := ⟨x,hx⟩
    have he := W.two_nsmul_of_unit_radices 1 h₂ (Additive.ofMul (simsWeightStripMap G 2 3 a))
    have hk : a^2 ∈ (simsWeightStripMap G 2 3).ker := by
      change simsWeightStripMap G 2 3 (a^2)=1
      rw [map_pow]
      exact he
    rw [simsWeightStripMap_ker,show simsWeightSubgroup G 3=⊥ from hbot] at hk
    exact hk
  exact hnc (exponentTwoLayer_le_center_of_commutator_le hcent hsq le_rfl)

end Erdos1160.Higman
