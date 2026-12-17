module

public import Erdos1160.HigmanSimsFrattiniWedgeExponent
import all Erdos1160.HigmanSimsFirstHeightBudget

/-! # Raw and eight-wedge digit costs at arbitrary ordinary third height -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem wedge_cost_cancel {A V r q D y z d s H k F x : ℕ} (hF : F≤s*r) (hq : q≤r)
    (hD : r≤D) (ht : r+y+x+H=z) (hp : A≤d*z+r*(H+y)+H^2)
    (hb : V≤(r-q)*D+r^2+2*d*q+H*(D-r)+F*H+s*k) :
    A+(V+2*8*d*q+y*(D-r))+(x+q)*D ≤ z*D+d*z+r^2+18*d*q+s*(r*H+k)+H^2 := by
  have hrq := Nat.sub_add_cancel hq
  have hDr := Nat.sub_add_cancel hD
  have he : (r-q)*D+H*(D-r)+y*(D-r)+r*(H+y)+(x+q)*D=z*D := by
    nlinarith only [congrArg (·*D) hrq,congrArg (·*D) ht,congrArg (y*·) hDr,congrArg (H*·) hDr]
  nlinarith only [he,hp,hb,Nat.mul_le_mul_right H hF]

/-- Both costs retain the true third height, higher-pair cost, and total breadth. -/
theorem SimsOuterProfile.Witness.third_height_costs {m d : ℕ} {P : SimsOuterProfile m d m}
    {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G) (hc : 3≤m)
    (hflag : P.coreSize≤P.layout.layerSize 2+1) :
    let z := m-d
    let s := P.coreSize
    let r := P.layout.layerSize 2
    let H := P.tailHeight
    let D := d.choose 2
    let q := s-2
    let x := P.firstExcess
    let Q := (d-s).choose 2
    let E := simsPowerArrayExponent P.layout P.radixExponent m+
      (W.decomposableBracketExponent q+2*8*d*q+(P.height 2-r)*(D-r))
    P.totalExponent+x*D+r^2+Q*P.totalBreadth ≤ z*D+d*z+s*(r*H+P.higherPairs)+H^2 ∧
      E+(x+q)*D ≤ z*D+d*z+r^2+18*d*q+s*(r*H+P.higherPairs)+H^2 := by
  intro z s r H D q x Q E
  refine ⟨W.totalExponent_add_firstExcess_le hc,?_⟩
  have hsplit := first_excess_split (P := P) hc
  change d+x+P.height 2+H=m at hsplit
  have hrh : r≤P.height 2 := layerSize_le_height P 2
  have hrD : r≤D := (show r ≤ D-(d-s).choose 2 from by
    have he := Nat.card_le_card_of_injective P.sites.secondSite P.sites.secondSite.injective
    simpa only [Nat.card_fin,card_simsFirstPairWithCoreEndpoint,P.2.1.property] using he).trans (Nat.sub_le _ _)
  have hp := power_arbitrary_radix_le (P := P) hc
  have hb := W.decomposableBracketExponent_le_tailPairs q
  have hF : Nat.card P.sites.Mixed ≤ s*r := by
    rw [P.sites.card_mixed]
    exact (Nat.sub_le _ _).trans ((Finset.card_le_univ _).trans_eq (by rw [Fintype.card_fin]; exact Nat.mul_comm _ _))
  have hq : q≤r := by change s≤r+1 at hflag; dsimp only [q]; omega
  have ht : r+(P.height 2-r)+x+H=z := by dsimp only [z]; omega
  exact wedge_cost_cancel hF hq hrD ht hp hb

end Erdos1160.Higman
