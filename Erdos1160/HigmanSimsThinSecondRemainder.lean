module

public import Erdos1160.HigmanSimsThirdBreadthRank
import all Erdos1160.HigmanSimsShallowLeastCore
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.RefinedBounds

/-! # The actual second-factor rank and the order of the ordinary third subgroup -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- The actual second-factor rank, third-group height and abelianization pay for the ordinary chart
through the outside pairs. The bound permits any third-group exponent in class three. -/
def ThirdBreadthRankPaid (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  let d := Group.rank G
  let r := Group.rank (SimsOrdinaryLayer G 1)
  let u := r+1
  let H := (Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)).log2
  let x := (Nat.card (Abelianization G)).log2-d
  ∃ K, OrdinaryThirdPairBound (m-d) r H K G ∧
    u*(2*d.choose 2+u*K+H^2) ≤ u*(m+x*d.choose 2+r^2)+(d-u).choose 2*H

/-- Every group satisfying the intrinsic breadth estimate belongs to the counted logarithmic family. -/
theorem hasSimsLogProfile_of_third_breadth {m : ℕ} {G : FiniteGrp.{0}} (hm : 256 ≤ m)
    (hG : Nat.card G=2^m) (h : ThirdBreadthRankPaid m G) : HasSimsLogProfile m G := by
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  have hr := S.second_rank.symm.trans hsecond
  let : Module.Finite (ZMod 2) (OrdinaryLeadingSpace G) := Module.Finite.of_basis S.basis
  have hflag := S.isFlag.length_le_rank_add_one
  rw [Module.finrank_eq_card_basis S.basis,Fintype.card_fin,hsecond,← hcore] at hflag
  have hc : 3 ≤ m := by omega
  have hs := first_excess_split (P := P) hc
  obtain ⟨K,hpair,hpaid⟩ := h
  rw [W.card_ordinary_third hG hc,Nat.log2_two_pow,hr] at hpair hpaid
  rw [W.card_abelianization,Nat.log2_two_pow] at hpaid
  exact ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,Or.inl ⟨⟨W⟩,
    W.exponent_le_of_third_breadth hm hG hc K hflag hpair hpaid⟩⟩

/-- If the ordinary third subgroup has order two, two excess abelianization bits suffice at every rank. -/
theorem thirdBreadthRankPaid_of_third_order_two {m : ℕ} {G : FiniteGrp.{0}} (hm : 256 ≤ m)
    (hG : Nat.card G=2^m) (hthird : Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)=2)
    (hx : Group.rank G+2 ≤ (Nat.card (Abelianization G)).log2) : ThirdBreadthRankPaid m G := by
  let d := Group.rank G
  let r := Group.rank (SimsOrdinaryLayer G 1)
  let x := (Nat.card (Abelianization G)).log2-d
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,_,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  have hr : r=P.layout.layerSize 2 := S.second_rank.symm.trans hsecond
  have hc : 3 ≤ m := by omega
  have hH := W.card_ordinary_third hG hc
  rw [hthird] at hH
  have htail := Nat.pow_right_injective (by decide : 1<2) (hH.symm.trans (pow_one 2).symm)
  have hs := first_excess_split (P := P) hc
  have hsmall := layerSize_le_height P 2
  have hrm : r+1 ≤ m := by omega
  unfold ThirdBreadthRankPaid
  simp only [hthird,show Nat.log2 2=1 by decide,Nat.mul_one,one_pow]
  refine ⟨r,Or.inr ⟨Or.inl le_rfl,by simp [r]⟩,?_⟩
  change (r+1)*(2*d.choose 2+(r+1)*r+1) ≤ (r+1)*(m+x*d.choose 2+r^2)+(d-(r+1)).choose 2
  apply le_trans _ (Nat.le_add_right _ _)
  apply Nat.mul_le_mul_left
  have he : 2 ≤ x := by dsimp only [x,d]; omega
  nlinarith only [Nat.mul_le_mul_right (d.choose 2) he,hrm]

private theorem choose_outside_thin {d u : ℕ} (hu : 1 ≤ u) (hd : 8*u ≤ d) :
    d^2 ≤ 4*(d-u).choose 2 := by
  have hsub := Nat.sub_add_cancel (show u ≤ d by omega)
  have hgap : 8*(d-u) ≥ 7*d := by omega
  have hgap' : 4*((d-u)-1) ≥ 3*d := by omega
  have hmul := Nat.mul_le_mul hgap hgap'
  have h₂ := Nat.choose_two_right (d-u)
  have hpar := (Nat.even_mul_pred_self (d-u)).two_dvd
  have hh := Nat.div_mul_cancel hpar
  rw [h₂]
  nlinarith only [hmul,hh]

/-- In class three a sufficiently thin second factor is counted using the third subgroup alone.
For fixed rank ratio the second-factor rank may grow as the cube root of the group rank squared. -/
theorem thirdBreadthRankPaid_of_thin_second {m : ℕ} {G : FiniteGrp.{0}}
    (hclass : (⊤ : Subgroup G).lowerCentralSeries 3=⊥)
    (h :
      let d := Group.rank G
      let u := Group.rank (SimsOrdinaryLayer G 1)+1
      let H := (Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)).log2
      8*u ≤ d ∧ 8*u ≤ H ∧ 16*u^3 ≤ d^2 ∧ 16*u*H ≤ d^2) : ThirdBreadthRankPaid m G := by
  let d := Group.rank G
  let r := Group.rank (SimsOrdinaryLayer G 1)
  let u := r+1
  let H := (Nat.card ((⊤ : Subgroup G).lowerCentralSeries 2)).log2
  let Q := (d-u).choose 2
  obtain ⟨hd,hH,hcube,hprod⟩ := h
  change 8*u ≤ d at hd
  change 8*u ≤ H at hH
  change 16*u^3 ≤ d^2 at hcube
  change 16*u*H ≤ d^2 at hprod
  refine ⟨r*H,Or.inr ⟨Or.inr hclass,le_rfl⟩,?_⟩
  apply le_trans _ (Nat.le_add_left _ _)
  change u*(2*d.choose 2+u*(r*H)+H^2) ≤ Q*H
  have hq : d^2 ≤ 4*Q := choose_outside_thin (Nat.succ_pos r) hd
  have hD : 2*d.choose 2 ≤ d^2 := by
    rw [Nat.choose_two_right]
    have hp := Nat.div_mul_le_self (d*(d-1)) 2
    nlinarith only [hp,Nat.mul_le_mul_left d (Nat.sub_le d 1)]
  have hr : r ≤ u := Nat.le_succ r
  have hsmall := Nat.mul_le_mul_right H (Nat.mul_le_mul_left (u^2) hr)
  nlinarith only [hsmall,Nat.mul_le_mul_right H hcube,Nat.mul_le_mul_right H hprod,
    Nat.mul_le_mul_left u hD,Nat.mul_le_mul_right (d^2) hH,Nat.mul_le_mul_right H hq]

/-- The surviving finite family violates the intrinsic breadth and second-rank estimate. -/
def ThinSecondMiddleRankRemainder (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  DeepOrdinaryThirdMiddleRankRemainder m G ∧ ¬ ThirdBreadthRankPaid m G

/-- Only groups outside the ordinary third breadth estimate enter the seven-allowance finite premise. -/
theorem powerUpperBound_257_sixteen_of_thin_second
    (h : ∀ n, 256 ≤ n → n < 3007000000000 →
      (gWith (ThinSecondMiddleRankRemainder n) (2^n) : ℝ) ≤ 7*(2:ℝ)^(higmanExponent (n+1)-n)) :
    PowerUpperBound 257 16 := by
  apply powerUpperBound_257_sixteen_of_deep_ordinary_third
  intro n hn hcut
  apply le_trans _ (h n hn hcut)
  apply (Nat.cast_le (α := ℝ)).mpr (Higman.gWith_le_of_order_cover ?_)
  intro G hG hR
  exact ⟨hR,fun hb => hR.2.1 (hasSimsLogProfile_of_third_breadth hn hG hb)⟩

end Erdos1160

/-- info: 'Erdos1160.powerUpperBound_257_sixteen_of_thin_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.powerUpperBound_257_sixteen_of_thin_second
