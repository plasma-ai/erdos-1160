module

public import Erdos1160.OrderThirtyTwoRankChartCenterCount
public import Erdos1160.RankTwoElementaryCenterFrattiniObstruction
public import Erdos1160.GroupExtensionKernelCount

import all Erdos1160.OrderThirtyTwoRankChartCenterCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

/-!
# Rank-five Frattini kernels of rank two with center of order eight

The exclusion of three ranked charts leaves nine covering models. Each of
the nine centers contains an element whose square is nonidentity.
-/

@[expose] public section

set_option autoImplicit false

open GroupExtension Subgroup

namespace Erdos1160

/-- The ambient rank-five family with rank-two Frattini subgroup and center of order eight. -/
def RankFiveRankTwoCenterEightFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Group.rank (frattini P) = 2 ∧ Nat.card (center (frattini P)) = 8

/-- The nine chart indices that can cover the family. -/
def rankFiveRankTwoCenterEightChart : Fin 9 → Fin 95 :=
  ![2, 3, 4, 19, 20, 21, 25, 34, 39]

private abbrev Q := Multiplicative (Fin 5 → ZMod 2)

private instance (j : Fin 95) : Fintype (OrderThirtyTwoRankModel j) :=
  inferInstanceAs (Fintype (Fin 16 × ZMod 2))

private instance (j : Fin 95) : DecidableEq (OrderThirtyTwoRankModel j) :=
  inferInstanceAs (DecidableEq (Fin 16 × ZMod 2))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem rankTwoCenterEightChart_index (j : Fin 95) :
    (orderThirtyTwoRankChart j).rank = 2 → orderThirtyTwoRankCenterSize j = 8 →
      (¬ (j = 26 ∨ j = 33 ∨ j = 40)) → ∃ i, j = rankFiveRankTwoCenterEightChart i := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem rankTwoCenterEightChart_properties (i : Fin 9) :
    let j := rankFiveRankTwoCenterEightChart i
    (orderThirtyTwoRankChart j).rank = 2 ∧ orderThirtyTwoRankCenterSize j = 8 ∧
      ∃ z : OrderThirtyTwoRankModel j, z ∈ center (OrderThirtyTwoRankModel j) ∧ z ^ 2 ≠ 1 := by
  fin_cases i <;> decide +kernel

/-- The covering models have order 32, rank two and a nonelementary center of order eight. -/
theorem rankFiveRankTwoCenterEightChart_properties (i : Fin 9) :
    let N := OrderThirtyTwoRankModel (rankFiveRankTwoCenterEightChart i)
    Nat.card N = 32 ∧ Group.rank N = 2 ∧ Nat.card (center N) = 8 ∧
      ∃ z : center N, (z : N) ^ 2 ≠ 1 := by
  obtain ⟨hrank, hcenter, z, hz, hsq⟩ := rankTwoCenterEightChart_properties i
  let j := rankFiveRankTwoCenterEightChart i
  change Nat.card (OrderThirtyTwoRankModel j) = 32 ∧ Group.rank (OrderThirtyTwoRankModel j) = 2 ∧
    Nat.card (center (OrderThirtyTwoRankModel j)) = 8 ∧
    ∃ x : center (OrderThirtyTwoRankModel j), (x : OrderThirtyTwoRankModel j) ^ 2 ≠ 1
  exact ⟨(Nat.card_congr (orderThirtyTwoRankEquiv j)).trans (Nat.card_fin 32),
    (orderThirtyTwoRankModel_rank j).trans hrank,
    (card_center_orderThirtyTwoRankModel j).trans hcenter, ⟨z, hz⟩, hsq⟩

private theorem rankFive_frattini_order (P : FiniteGrp.{0})
    (hP : Nat.card P = 1024) (hr : Group.rank P = 5) : Nat.card (frattini P) = 32 := by
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  have h := (frattini P).card_mul_index
  rw [(frattini P).index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at h
  omega

/-- Chart 26, 33 and 40 exclusions apply to the actual Frattini subgroup. -/
theorem rankFiveRankTwoCenterEight_frattini_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 1024) (h : RankFiveRankTwoCenterEightFrattini P) :
    ∃ i : Fin 9, Nonempty (frattini P ≃* OrderThirtyTwoRankModel (rankFiveRankTwoCenterEightChart i)) := by
  obtain ⟨hr, hkernel, hZ⟩ := h
  have hN := rankFive_frattini_order P hP hr
  obtain ⟨j, hj, _, ⟨e⟩⟩ := order_thirty_two_low_rank_chart_cover (frattini P) hN
    (hkernel.trans_le (by decide))
  have hZ' : orderThirtyTwoRankCenterSize j = 8 := by
    rw [← card_center_orderThirtyTwoRankModel, ← Nat.card_congr (centerCongr e).toEquiv]
    exact hZ
  have hnot : ¬ (j = 26 ∨ j = 33 ∨ j = 40) := fun hexcluded =>
    orderThirtyTwo_rankTwoElementaryCenter_not_frattini P hP j hexcluded ⟨e⟩
  obtain ⟨i, hi⟩ := rankTwoCenterEightChart_index j (hj.trans hkernel) hZ' hnot
  exact ⟨i, hi ▸ ⟨e⟩⟩

/-- The elementary-center part of the family contains no groups. -/
theorem order1024_rankFiveRankTwoCenterEight_elementary_eq_zero :
    gWith (fun P : FiniteGrp.{0} => RankFiveRankTwoCenterEightFrattini P ∧
      ∀ z : center (frattini P), (z : frattini P) ^ 2 = 1) 1024 = 0 := by
  let F (P : FiniteGrp.{0}) := RankFiveRankTwoCenterEightFrattini P ∧
    ∀ z : center (frattini P), (z : frattini P) ^ 2 = 1
  change gWith F 1024 = 0
  have hempty : {P : FiniteGrp.{0} | Nat.card P = 1024 ∧ F P} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro P ⟨hP, hF, helem⟩
    obtain ⟨i, ⟨e⟩⟩ := rankFiveRankTwoCenterEight_frattini_chart_cover P hP hF
    obtain ⟨_, _, _, z, hsq⟩ := rankFiveRankTwoCenterEightChart_properties i
    have hz : e (↑((centerCongr e).symm z) : frattini P) = (z : _) :=
      congrArg Subtype.val ((centerCongr e).apply_symm_apply z)
    have h := congrArg e (helem ((centerCongr e).symm z))
    apply hsq
    simpa only [map_pow, map_one, hz] using h
  rw [gWith, hempty, Set.image_empty, Set.ncard_empty]

/-- The family is covered by binary-five extensions of the nine surviving models. -/
theorem gWith_order1024_rankFiveRankTwoCenterEight_le_of_chart_bounds
    (budget : Fin 9 → ℕ)
    (hbudget : ∀ i : Fin 9,
      gWith (fun P : FiniteGrp.{0} =>
        Nonempty (GroupExtension (OrderThirtyTwoRankModel (rankFiveRankTwoCenterEightChart i)) P
          (Multiplicative (Fin 5 → ZMod 2))))
        1024 ≤ budget i) :
    gWith RankFiveRankTwoCenterEightFrattini 1024 ≤ ∑ i, budget i := by
  let F (i : Fin 9) (P : FiniteGrp.{0}) :=
    Nonempty (GroupExtension (OrderThirtyTwoRankModel (rankFiveRankTwoCenterEightChart i)) P Q)
  apply (Higman.gWith_le_sum_of_order_cover F (n := 1024) ?_).trans
    (Finset.sum_le_sum fun i _ => hbudget i)
  intro P hP hF
  obtain ⟨i, ⟨e⟩⟩ := rankFiveRankTwoCenterEight_frattini_chart_cover P hP hF
  have hpg : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨q⟩ := frattini_binary_coordinates hpg
  let q' : (P ⧸ frattini P) ≃* Q := by
    change P ⧸ frattini P ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hF.1]
    exact q
  exact ⟨i, ⟨changeKernel e.symm (extensionOfQuotient (frattini P) q')⟩⟩

end Erdos1160

/-- info: 'Erdos1160.order1024_rankFiveRankTwoCenterEight_elementary_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rankFiveRankTwoCenterEight_elementary_eq_zero

/-- info: 'Erdos1160.gWith_order1024_rankFiveRankTwoCenterEight_le_of_chart_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1024_rankFiveRankTwoCenterEight_le_of_chart_bounds
