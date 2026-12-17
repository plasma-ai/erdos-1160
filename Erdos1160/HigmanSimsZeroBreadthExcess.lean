module

public import Erdos1160.HigmanSimsParityRankRemainder
import all Erdos1160.HigmanSimsSingleExcessBreadthBudget
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsSingleFirstExcess
import all Erdos1160.TwoGroupCentralSquaresThirdLayerTwo
import all Erdos1160.PrimeTriangularPresentation

/-!
# The second ordinary radix and the zero-breadth remainder
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

open CyclicChartAttachment Subgroup
attribute [local instance] simsReadLayerCommGroup

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*} [Group G] [Finite G]
  [Group.IsNilpotent G] (W : P.Witness G)

/-- In an abelian 2-group the first excess bounds the orders of all squares. -/
private theorem abelian_pow_excess_succ {A : Type*} [CommGroup A] [Finite A] {d x : ℕ}
    (hA : Nat.card A=2^(d+x)) (hd : Group.rank A=d) (a : A) : a^(2^(x+1))=1 := by
  let R := exponentTwoLayer (⊤ : Subgroup A)
  have hR : Nat.card R=2^x := card_exponentTwoLayer_top_of_rank_order hA hd
  let u : R := ⟨a^2,square_mem_exponentTwoLayer (Subgroup.mem_top _)⟩
  have hp : u^(2^x)=1 := hR ▸ pow_card_eq_one'
  have he := congrArg Subtype.val hp
  change (a^2)^(2^x)=1 at he
  rwa [← pow_mul,← pow_succ'] at he

include W in
/-- Every weight-two relative radix is bounded by the first excess plus one,
independently of the number of higher ordinary layers. -/
theorem second_radix_le_firstExcess_succ (hG : Nat.card G=2^m) (hd : Group.rank G=d)
    (j : Fin (P.layout.layerSize 2)) : P.radixExponent 2 j≤P.firstExcess+1 := by
  let A := SimsReadLayer G 1
  have hcard := W.chart.actual.card_homogeneousLayer_eq_two_pow (by decide : 0<1)
  rw [W.radix] at hcard
  change Nat.card A=2^P.height 1 at hcard
  have hd₁ : d≤P.height 1 := P.2.1.property.ge.trans (layerSize_le_height P 1)
  have hh : P.height 1=d+P.firstExcess := by change P.height 1=d+(P.height 1-d); omega
  have hA : Nat.card A=2^(d+P.firstExcess) := hcard.trans (congrArg (2^·) hh)
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  have hr : Group.rank A=d :=
    ((C.layer_rank 0).trans (Group.rank_congr (simsWeightFactorEquivStrip G 1))).symm.trans
      (C.first_rank.trans hd)
  let N := 2^(P.firstExcess+1)
  have hfirst (a : SimsReadAddLayer G 1) : N • a=0 := abelian_pow_excess_succ hA hr a.toMul
  have hgen := W.chart.actual.coreBracket_generates_of_secondMarks P.sites.mark P.sites.weight_mark
    P.sites.a P.sites.b (fun k => W.chart.eq_mark_of_bracket_eq_single
      (P.sites.mark.strictMono (P.sites.lt k)) (W.second k))
  have hsecond : N • AddMonoidHom.id (SimsReadAddLayer G 2)=0 := by
    apply AddMonoidHom.eq_of_eqOn_dense hgen.1
    rintro _ ⟨u,_,v,_,rfl⟩
    change (N • simsRightHomogeneousBracket G 1 1 u) v=0
    rw [← map_nsmul,hfirst,map_zero,AddMonoidHom.zero_apply]
  let X := W.chart.actual
  let v := simsWeightChartProjectedMarks P.layout X.mark X.mark_weight 2
  let B := PrimePresentation.generatorPrefix v j.val
  let D := PrimePresentation.generatorPrefix v (j.val+1)
  have hpow : v j^N=1 := DFunLike.congr_fun hsecond (Additive.ofMul (v j))
  have hsmall : Nat.card D≤N*Nat.card B := by
    dsimp only [D]
    rw [PrimePresentation.generatorPrefix_succ v j]
    exact PrimePresentation.card_closure_insert_pow_le (by dsimp [N]; positivity) B (v j)
      (by rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _) (hpow ▸ B.one_mem)
  have hrel := X.layer_relIndex 2 (by decide) j
  change B.relIndex D=2^X.radixExponent 2 j at hrel
  have hsize := B.relIndex_mul_card D
  rw [inf_eq_left.mpr (PrimePresentation.generatorPrefix_mono v (Nat.le_succ _))] at hsize
  have hnum := Nat.le_of_mul_le_mul_right (hsize.le.trans hsmall) (show 0<Nat.card B from Nat.card_pos)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  simpa only [hrel,X,W.radix,N] using hnum

/-- At breadth zero, all profiles with at least two extra abelianization
bits fit the existing first-height allowance. -/
theorem firstHeightWindow_of_zeroBreadth_twoExcess {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
    (W : P.Witness G) (hG : Nat.card G=2^m) (hd : Group.rank G=d)
    (hc : 3≤c) (hz : 1000000000000≤m-d) (hlo : 199*(m-d)≤100*d)
    (hhi : 100*d≤201*(m-d)) (hx : 2≤P.firstExcess) (hB : P.totalBreadth=0) : SimsFirstHeightWindow P := by
  let z := m-d
  let r := P.layout.layerSize 2
  let D := d.choose 2
  have hH : P.tailHeight=0 := by
    have hh := Finset.sum_le_sum (s := Finset.Ico 2 c) (fun i hi => W.successor_le_breadth (i := i) hi)
    rw [← Finset.mul_sum,Finset.sum_Ico_add'] at hh
    change (∑ i ∈ Finset.Ico (2+1) (c+1), P.height i) ≤ P.coreSize*P.totalBreadth at hh
    rw [hB,Nat.mul_zero,Finset.Ico_add_one_right_eq_Icc] at hh
    exact Nat.eq_zero_of_le_zero hh
  have hT : P.higherPairs=0 := by
    have hh := simsHigherHeightPairs_le_half P.height c
    change P.higherPairs≤P.tailHeight^2/2 at hh
    rw [hH] at hh
    exact Nat.eq_zero_of_le_zero hh
  have hD : 1975*z^2≤1000*D := by
    simpa only [Nat.sub_zero] using singleExcess_outsidePairs (s := 0) hz hlo (by simp)
  refine ⟨hc,by omega,by omega,by omega,?_⟩
  change P.coreSize*(r*P.tailHeight+P.higherPairs)+P.tailHeight^2+4*z^2≤P.firstExcess*D+r^2+_*P.totalBreadth
  simp only [hH,hT,hB,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.zero_pow (by decide : 0<2)]
  by_cases hx₂ : P.firstExcess=2
  · have he (j : Fin r) : P.radixExponent 2 j≤3 := by
      have h := W.second_radix_le_firstExcess_succ hG hd j
      omega
    have hh : P.height 2≤3*r := by
      change (∑ j, P.radixExponent 2 j)≤3*r
      have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => he j
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm r 3] using h
    have hsplit := first_excess_split (P := P) hc
    have hzr : z≤4*r := by dsimp only [z]; omega
    rw [hx₂]
    nlinarith only [hD,Nat.pow_le_pow_left hzr 2,Nat.zero_le (z^2)]
  · have hmul := Nat.mul_le_mul_right D (show 3≤P.firstExcess by omega)
    nlinarith only [hD,hmul,Nat.zero_le (r^2),Nat.zero_le (z^2)]

end Erdos1160.Higman.SimsOuterProfile.Witness

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.firstHeightWindow_of_zeroBreadth_twoExcess' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.firstHeightWindow_of_zeroBreadth_twoExcess
