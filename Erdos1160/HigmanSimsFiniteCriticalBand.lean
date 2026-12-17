module

public import Erdos1160.HigmanSimsFiniteSingletonCharts
import all Erdos1160.HigmanSimsFiniteBreadthTwoCover
import all Erdos1160.HigmanSimsFirstHeightBudget

/-! # The finite middle-rank remainder outside the critical band -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- No group in the finite middle-rank remainder has generating rank in
the interval from 389/200 to 411/200 times its complement from complement 8192 onward. -/
theorem not_deepOrdinaryThird_of_finite_8192_critical_band {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 8192≤m-Group.rank G)
    (hlo : 389*(m-Group.rank G)≤200*Group.rank G)
    (hhi : 200*Group.rank G≤411*(m-Group.rank G)) :
    ¬ DeepOrdinaryThirdMiddleRankRemainder m G := by
  intro h
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  let d := Group.rank G
  let z := m-d
  change 8192≤z at hz
  change 389*z≤200*d at hlo
  change 200*d≤411*z at hhi
  have hdm : d≤m := by dsimp only [z] at hz; omega
  have hdz : d+z=m := Nat.add_sub_of_le hdm
  have hc : 3≤m := by omega
  have hp : ParityMiddleRankRemainder m G := h.1.1
  have h4 : FourthHeightMiddleRankRemainder m G := hp.1.1.1
  obtain ⟨hA,ht⟩ := h.small_critical_first_third hG hz (by change 193*z≤100*d; omega)
    (by change 100*d≤207*z; omega)
  obtain ⟨S,⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P,W,hcore,hsecond,_⟩ := C.exists_frattiniParityProfile S hG (d := d) rfl (C.weight_le_of_card hG)
  rw [W.card_abelianization,Nat.log2_two_pow] at hA
  have hx : P.firstExcess=0 := by change P.height 1-d=0; change P.height 1=d at hA; omega
  have h₁ := P.binaryFirst_of_zero_firstExcess hx
  have h₃ := W.chart.actual.card_homogeneousLayer_eq_two_pow (by decide : 0<3)
  rw [W.radix] at h₃
  change Nat.card (SimsReadLayer G 3)=2^P.height 3 at h₃
  have hthird : P.height 3=1 := Nat.pow_right_injective (by decide : 1<2)
    (h₃.symm.trans ((Nat.card_congr (simsWeightFactorEquivStrip G 3).toEquiv).symm.trans ht))
  by_cases hB : 3≤P.totalBreadth
  · exact h.2.1 (finite_singleton_raw_or_wedge_of_complement_8192 W hc le_rfl S hcore hsecond h₁ hthird hB hz hlo hhi)
  let r := P.layout.layerSize 2
  let s := P.coreSize
  have htri : s≤95 ∨ ¬r+4≤(s-1).choose 2 := by
    by_contra! hh
    exact hp.2 ⟨⟨d,by omega⟩,⟨⟨m,by omega⟩,hc⟩,P,W,
      Or.inr ⟨S,hcore,hsecond,by omega,hh.2,Or.inl (show 5*z≤3*d by omega)⟩⟩
  rcases W.finite_breadthTwo_cover hG hc h₁ hthird (by omega) hz
      (show 19*z≤10*d by omega) (show 10*d≤21*z by omega) htri h4.1 with hdouble | hfourth
  · exact h4.2.2 (Or.inl (Or.inr hdouble.longDoubleFourth))
  · exact h4.2.2 (Or.inr (Or.inl hfourth))

/-- The earlier rank interval is covered by the smaller-complement theorem. -/
theorem not_deepOrdinaryThird_of_finite_wide_critical_band {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 65536≤m-Group.rank G)
    (hlo : 79*(m-Group.rank G)≤40*Group.rank G)
    (hhi : 40*Group.rank G≤81*(m-Group.rank G)) :
    ¬ DeepOrdinaryThirdMiddleRankRemainder m G :=
  not_deepOrdinaryThird_of_finite_8192_critical_band hG (by omega) (by omega) (by omega)

/-- The one-percent rank interval is contained in the wider critical band. -/
theorem not_deepOrdinaryThird_of_finite_critical_band {m : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G=2^m) (hz : 65536≤m-Group.rank G)
    (hlo : 199*(m-Group.rank G)≤100*Group.rank G)
    (hhi : 100*Group.rank G≤201*(m-Group.rank G)) :
    ¬ DeepOrdinaryThirdMiddleRankRemainder m G :=
  not_deepOrdinaryThird_of_finite_wide_critical_band hG hz (by omega) (by omega)

end Erdos1160
