module

public import Erdos1160.HigmanSimsFrattiniWedgeExponent
import all Erdos1160.HigmanSimsFirstHeightBudget
import Erdos1160.HigmanSimsThirdEightLedger

/-! # Raw and wedge costs at three bits of ordinary third height -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The raw row saves the outside first pairs. In the wedge row the high digits of the second layer
cancel its power correction, leaving only its squared rank and the higher mixed sites. -/
theorem SimsOuterProfile.Witness.third_eight_costs {m d : ℕ} {P : SimsOuterProfile m d m}
    {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G) (hc : 3≤m)
    (hH : P.tailHeight=3) (hflag : P.coreSize≤P.layout.layerSize 2+1) :
    let z := m-d
    let s := P.coreSize
    let r := P.layout.layerSize 2
    let D := d.choose 2
    let q := s-2
    let x := P.firstExcess
    let Q := (d-s).choose 2
    let E := simsPowerArrayExponent P.layout P.radixExponent m+
      (W.decomposableBracketExponent q+2*8*d*q+(P.height 2-r)*(D-r))
    P.totalExponent+x*D+r^2+Q ≤ z*D+d*z+s*(3*r+4)+9 ∧
      E+(x+q)*D ≤ z*D+d*z+r^2+18*d*q+3*s*r+4*s+9 := by
  intro z s r D q x Q E
  change s≤r+1 at hflag
  have hsplit := first_excess_split (P := P) hc
  rw [hH] at hsplit
  change d+x+P.height 2+3=m at hsplit
  have hdz : d+z=m := Nat.add_sub_of_le (by omega)
  have hrh : r≤P.height 2 := layerSize_le_height P 2
  have hrD : r≤D := (show r ≤ D-(d-s).choose 2 from by
    have he := Nat.card_le_card_of_injective P.sites.secondSite P.sites.secondSite.injective
    simpa only [Nat.card_fin,card_simsFirstPairWithCoreEndpoint,P.2.1.property] using he).trans (Nat.sub_le _ _)
  have hf := simsHigherHeightPairs_le_half P.height m
  change P.higherPairs≤P.tailHeight^2/2 at hf
  rw [hH] at hf
  change P.higherPairs≤4 at hf
  have hB : 1≤P.totalBreadth := by
    have hh := Finset.sum_le_sum (fun i (hi : i ∈ Finset.Ico 2 m) => W.successor_le_breadth hi)
    rw [← Finset.mul_sum, Finset.sum_Ico_add'] at hh
    change (∑ i ∈ Finset.Ico (2+1) (m+1), P.height i) ≤ s*P.totalBreadth at hh
    rw [Finset.Ico_add_one_right_eq_Icc] at hh
    change P.tailHeight ≤ s*P.totalBreadth at hh
    by_contra! hb
    rw [show P.totalBreadth=0 by omega,Nat.mul_zero,hH] at hh
    omega
  have hraw : P.totalExponent+x*D+r^2+Q ≤ z*D+d*z+s*(3*r+4)+9 := by
    have hb := W.totalExponent_add_firstExcess_le hc
    rw [hH] at hb
    change P.totalExponent+x*D+r^2+Q*P.totalBreadth ≤ z*D+d*z+s*(r*3+P.higherPairs)+3^2 at hb
    exact third_eight_raw_cost hf hB hb
  have hp := power_arbitrary_radix_le (P := P) hc
  rw [hH] at hp
  have hb := W.decomposableBracketExponent_le_tailPairs q
  rw [hH] at hb
  have hF : Nat.card P.sites.Mixed ≤ s*r := by
    rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  have hq : q≤r := by dsimp only [q]; omega
  have hcost : E+(x+q)*D ≤ z*D+d*z+r^2+18*d*q+3*s*r+4*s+9 := by
    change simsPowerArrayExponent P.layout P.radixExponent m ≤ d*z+r*(3+(P.height 2-r))+3^2 at hp
    change W.decomposableBracketExponent q ≤ (r-q)*D+r^2+2*d*q+3*(D-r)+Nat.card P.sites.Mixed*3+s*P.higherPairs at hb
    have ht : r+(P.height 2-r)+x+3=z := by
      have := Nat.sub_add_cancel hrh
      omega
    exact third_eight_wedge_cost hf hF hq hrD ht hp hb
  exact ⟨hraw,hcost⟩

end Erdos1160.Higman
