module

public import Erdos1160.HigmanSimsFrattiniRemainder
import all Erdos1160.HigmanSimsFrattiniJacobiBreadth
import all Erdos1160.HigmanSimsFirstHeightBudget
import all Erdos1160.HigmanSimsBinaryOrdinaryChain
import all Erdos1160.HigmanSimsCommonFirstDepth
import Erdos1160.NoncentralThirdLayerFourStructure
import all Erdos1160.HigmanSimsBreadthCutoff
import all Erdos1160.HigmanSimsRawBreadthDepth

/-!
# Small positive breadth with one extra abelianization bit
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem singleExcess_outsidePairs {d s z : ℕ} (hz : 1000000000000 ≤ z)
    (hd : 199*z ≤ 100*d) (hs : 500000*s ≤ z) :
    1975*z^2 ≤ 1000*(d-s).choose 2 := by
  let n := d-s
  have hn : 1988*z+1000 ≤ 1000*n := by dsimp only [n]; omega
  have h := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast at h
  have hsmall : 1988*(z:ℝ) ≤ 1000*((n:ℝ)-1) := by linarith only [h]
  have hpos : 1 ≤ (n:ℝ) := by linarith only [h,Nat.cast_nonneg (α := ℝ) z]
  have hsq := mul_self_le_mul_self (show 0 ≤ 1988*(z:ℝ) by positivity) hsmall
  have htarget : 1975*(z:ℝ)^2 ≤ 1000*(n.choose 2:ℕ) := by
    rw [Nat.cast_choose_two]
    nlinarith only [hsq,hpos,sq_nonneg (z:ℝ)]
  exact_mod_cast htarget

private theorem singleExcess_occupied_cost {d z s r H T B : ℕ}
    (hz : 1000000000000 ≤ z) (hd : 199*z ≤ 100*d) (hB : 1 ≤ B) (hB' : B ≤ 36)
    (hs : s^2 ≤ 3*z) (htri : s ≤ 95 ∨ ¬ r+4 ≤ (s-1).choose 2)
    (horder : 1+r+H=z) (hheight : H+s ≤ s*B+1998) (hpair : r*H+T ≤ z*H) :
    s*(r*H+T)+H^2+4*z^2 ≤ d.choose 2+r^2+(d-s).choose 2*B := by
  have hsmall : 500000*s ≤ z := by
    by_cases h : s ≤ 1500000
    · omega
    · have hmul := Nat.mul_le_mul_right s (by omega : 1500000 ≤ s)
      nlinarith only [hs,hmul]
  have hsquare : 1000*s^2 ≤ 2001*z := by
    rcases htri with hlo | hgap
    · have hsq := Nat.pow_le_pow_left hlo 2
      norm_num at hsq
      omega
    · by_cases hs' : 2 ≤ s
      · have hh : (s-1).choose 2 ≤ r+3 := by omega
        have hR := (Nat.cast_le (α := ℝ)).mpr hh
        rw [Nat.cast_choose_two,Nat.cast_sub (by omega : 1 ≤ s)] at hR
        push_cast at hR
        have hbound : s^2 ≤ 2*r+3*s+4 := by
          exact_mod_cast (show (s:ℝ)^2 ≤ 2*r+3*s+4 by nlinarith only [hR])
        omega
      · have hh : s=0 ∨ s=1 := by omega
        rcases hh with rfl | rfl
        · simp
        · simp only [one_pow,Nat.mul_one]; omega
  have hk : B-1+1=B := Nat.sub_add_cancel hB
  have hH : H ≤ s*(B-1)+1998 := by
    have he := congrArg (s*·) hk
    rw [Nat.mul_add,Nat.mul_one] at he
    omega
  have hH' : H ≤ 35*s+1998 := by
    have hh := Nat.mul_le_mul_left s (by omega : B-1 ≤ 35)
    nlinarith only [hh,hH]
  have hHsmall : 1000*H≤z := by omega
  have hr : 998*z ≤ 1000*r := by omega
  have hrsq : 995*z^2 ≤ 1000*r^2 := by
    nlinarith only [Nat.pow_le_pow_left hr 2,Nat.zero_le (z^2)]
  have hcost : 1000*s*H ≤ 2001*z*(B-1)+4*z := by
    nlinarith only [Nat.mul_le_mul_left s hH,Nat.mul_le_mul_right (B-1) hsquare,hsmall]
  have hHsq : 1000*H^2 ≤ z^2 := by
    nlinarith only [Nat.mul_le_mul_right H hHsmall,Nat.mul_le_mul_left z (by omega : H≤z)]
  have hQ := singleExcess_outsidePairs hz hd hsmall
  have hD := hQ.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (Nat.sub_le d s)))
  have he := congrArg (fun w : ℕ => w*z^2) hk
  nlinarith only [Nat.mul_le_mul_left s hpair,Nat.mul_le_mul_right z hcost,hHsq,he,
    Nat.mul_le_mul_right B hQ,hD,hrsq,Nat.mul_le_mul_right (z^2) hB',Nat.zero_le (z^2)]

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type} [Group G] [Finite G]
  [Group.IsNilpotent G] (W : P.Witness G)

include W in
/-- The actual successor shortfall persists with arbitrary first-layer height. -/
private theorem tail_add_secondBreadth_le (hc : 3 ≤ c) :
    P.tailHeight+P.coreSize*P.breadth 2 ≤ P.coreSize*P.totalBreadth+P.height 3 := by
  let I := Finset.Ico 2 c
  have hh : (∑ k ∈ I, P.height (k+1)) = P.tailHeight := by
    dsimp only [I]
    rw [Finset.sum_Ico_add']
    simp only [Nat.reduceAdd,Finset.Ico_add_one_right_eq_Icc,SimsOuterProfile.tailHeight]
  have hb : (∑ k ∈ I, P.coreSize*P.breadth k) = P.coreSize*P.totalBreadth := by
    rw [← Finset.mul_sum]; rfl
  have hi : 2 ∈ I := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hrest := Finset.sum_le_sum (s := I.erase 2) (fun k hk =>
    W.successor_le_breadth (i := k) (Finset.mem_of_mem_erase hk))
  have hleft := Finset.add_sum_erase I (fun k => P.height (k+1)) hi
  have hright := Finset.add_sum_erase I (fun k => P.coreSize*P.breadth k) hi
  simp only [Nat.reduceAdd] at hleft
  omega

include W in
/-- The existing first-height count covers small positive breadth whenever
the least core misses the triangular variable-wedge allowance. -/
theorem SimsOuterProfile.Witness.firstHeightWindow_of_singleExcess_smallBreadth
    (hG : Nat.card G=2^m) (hd : Group.rank G=d) (hx : P.firstExcess=1) (hc : 3 ≤ c)
    (hz : 1000000000000 ≤ m-d) (hlo : 199*(m-d) ≤ 100*d) (hhi : 10*d ≤ 21*(m-d))
    (hB : 1 ≤ P.totalBreadth) (hB' : P.totalBreadth ≤ 36)
    (htri : P.coreSize ≤ 95 ∨ ¬ P.layout.layerSize 2+4 ≤ (P.coreSize-1).choose 2) :
    SimsFirstHeightWindow P := by
  let z := m-d
  let r := P.layout.layerSize 2
  have h₂ := W.radix_one_of_single_firstExcess hG hd hx (i := 2) le_rfl
  have h₃ := W.radix_one_of_single_firstExcess hG hd hx (i := 3) (by decide)
  have h₂height : P.height 2=r := by
    change (∑ j, P.radixExponent 2 j)=P.layout.layerSize 2
    simp [h₂]
  have hsplit := first_excess_split (P := P) hc
  have horder : 1+r+P.tailHeight=z := by dsimp only [z]; omega
  have hs := simsCore_sq_le_three_mul_of_triangular_complement (by omega : 3072 ≤ z) (by omega : r≤z) htri
  have hi : 2 ∈ Finset.Ico 2 c := Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hb : P.breadth 2 ≤ P.totalBreadth := Finset.single_le_sum (f := P.breadth) (fun _ _ => Nat.zero_le _) hi
  have hbpos : 0 < P.breadth 2 := by
    by_contra! hn
    have hz₃ : P.height 3=0 := by have h := W.successor_le_breadth hi; simp_all
    have hBzero : P.totalBreadth=0 := by
      unfold SimsOuterProfile.totalBreadth
      apply Finset.sum_eq_zero
      intro j hj
      rcases eq_or_lt_of_le (Finset.mem_Ico.mp hj).1 with rfl | hj'
      · omega
      · have hheight : P.height j=0 := by
          by_contra! hp
          have h := W.height_pos_of_higher (i := 3) (by decide) (by omega : 3≤j)
            (Finset.mem_Ico.mp hj).2.le (Nat.pos_of_ne_zero hp)
          omega
        have h := (P.sites.breadth_spec W.chart.actual (by omega : 0<j)).1
        rw [W.breadth _ (by omega),W.radix] at h
        change P.breadth j≤P.height j at h
        omega
    omega
  have hheight := W.third_height_le_of_elementary_second_third h₂ h₃
  have hbound : P.height 3≤1998 := hheight.trans ((Nat.mul_le_mul_left 3
    (Nat.choose_le_choose 2 (by omega : P.breadth 2+1 ≤ 37))).trans_eq (by decide))
  have hshort := tail_add_secondBreadth_le W hc
  have hcost := singleExcess_occupied_cost (z := z) hz hlo hB hB' hs htri horder
    (by have h := Nat.mul_le_mul_left P.coreSize hbpos; omega) (height_pair_bounds (P := P) hc).2.2
  refine ⟨hc,by omega,by omega,hhi,?_⟩
  simpa only [hx,Nat.one_mul] using hcost

include W in
/-- In breadth zero, the commutator subgroup is central of exponent at
most two, so the exponent-two layer of the whole group is central. -/
theorem SimsOuterProfile.Witness.exponentTwoLayer_le_center_of_zero_breadth
    (hG : Nat.card G=2^m) (h₂ : ∀ j, P.radixExponent 2 j=1)
    (hc : 3 ≤ c) (hB : P.totalBreadth=0) : exponentTwoLayer (⊤ : Subgroup G) ≤ Subgroup.center G := by
  let R := simsWeightSubgroup G 2
  have hz := Finset.sum_le_sum (s := Finset.Ico 2 c) (fun i hi => W.successor_le_breadth (i := i) hi)
  rw [← Finset.mul_sum,Finset.sum_Ico_add'] at hz
  change (∑ i ∈ Finset.Ico (2+1) (c+1), P.height i) ≤ P.coreSize*P.totalBreadth at hz
  rw [hB,Nat.mul_zero,Finset.Ico_add_one_right_eq_Icc] at hz
  have ht : P.tailHeight=0 := Nat.eq_zero_of_le_zero hz
  have hsum : (∑ i ∈ Finset.Icc 1 c, P.height i) = m := sum_simsRadixProfileHeight P.1 P.2.1
  rw [split_heights (by omega : 1 ≤ c),split_heights (by omega : 2 ≤ c)] at hsum
  change P.height 1+(P.height 2+P.tailHeight)=m at hsum
  rw [ht,Nat.add_zero] at hsum
  have h₁ := W.card_weight_step 0
  change Nat.card (⊤ : Subgroup G) = 2^P.height 1*Nat.card R at h₁
  rw [Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv,hG] at h₁
  have hs := W.card_weight_step 1
  change Nat.card R = 2^P.height 2*Nat.card (simsWeightSubgroup G 3) at hs
  rw [hs,← Nat.mul_assoc,← pow_add,hsum] at h₁
  have hone : Nat.card (simsWeightSubgroup G 3)=1 :=
    Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^m) (h₁.symm.trans (Nat.mul_one _).symm)
  have hbot : simsWeightSubgroup G 3 = ⊥ := by
    by_contra h
    have he := (simsWeightSubgroup G 3).one_lt_card_iff_ne_bot.mpr h
    omega
  have hcent : R ≤ Subgroup.center G := Subgroup.commutator_top_right_eq_bot_iff_le_center.mp hbot
  have hsq (x : G) (hx : x ∈ R) : x^2=1 := by
    let a : R := ⟨x,hx⟩
    have he := W.two_nsmul_of_unit_radices 1 h₂ (Additive.ofMul (simsWeightStripMap G 2 3 a))
    have hk : a^2 ∈ (simsWeightStripMap G 2 3).ker := by
      change simsWeightStripMap G 2 3 (a^2)=1
      rw [map_pow]
      exact he
    rw [simsWeightStripMap_ker,hbot] at hk
    exact hk
  exact exponentTwoLayer_le_center_of_commutator_le hcent hsq le_rfl

end Erdos1160.Higman

namespace Erdos1160

open Higman

/-- A surviving single-excess chart in the critical rank band has total
ordinary breadth at least thirty-seven. -/
theorem FrattiniMiddleRankRemainder.singleExcess_breadth_gt {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (h : FrattiniMiddleRankRemainder m G) (W : P.Witness G) (S : SimsPrescribedFirstSecond G)
    (hcore : P.coreSize=S.flag.length) (hG : Nat.card G=2^m) (hd : Group.rank G=d)
    (hc : 3 ≤ c) (hcm : c ≤ m) (hx : P.firstExcess=1) (hz : 1000000000000 ≤ m-d)
    (hlo : 199*(m-d) ≤ 100*d) (hhi : 10*d ≤ 21*(m-d)) : 36 < P.totalBreadth := by
  by_contra! hB
  have h₂ := W.radix_one_of_single_firstExcess hG hd hx (i := 2) le_rfl
  have hb : 1 ≤ P.totalBreadth := by
    by_contra! hzero
    exact h.1.1.1.2.2.2.2 (W.exponentTwoLayer_le_center_of_zero_breadth hG h₂ hc (by omega))
  have hA : Nat.card (Abelianization G)=2^(d+1) := by
    rw [W.card_abelianization]
    change P.height 1-d=1 at hx
    rw [show P.height 1=d+1 by omega]
  have ht := (h.singleExcess_rank_core W S hcore hG hd hc hcm (by omega) hA).2
  have hwin := W.firstHeightWindow_of_singleExcess_smallBreadth hG hd hx hc hz hlo hhi hb hB ht
  exact h.1.1.2.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨d,c,P,⟨W⟩,hcm,hwin⟩))))

end Erdos1160

/--
info: 'Erdos1160.FrattiniMiddleRankRemainder.singleExcess_breadth_gt' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FrattiniMiddleRankRemainder.singleExcess_breadth_gt
