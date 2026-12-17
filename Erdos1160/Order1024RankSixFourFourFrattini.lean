module

public import Erdos1160.Order1024RankSixFourFourAction
import all Erdos1160.Order1024RankSixFourFourAction
import all Erdos1160.FourFourRankSixCoupledCount
import all Erdos1160.FourFourRankFiveHigherFastBudgets
import all Erdos1160.FourTimesFourFrattiniAction
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Rank-six noncentral C4 × C4 Frattini counts

The cyclic action has two marks. The higher action rows pair each
passive square with its first swap before taking the product.
-/

@[expose] public section

open CategoryTheory Finset GroupExtension Subgroup

namespace Erdos1160

local instance rankSixFourFourBudgetFintype : Fintype FourTimesFourKernel :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 4))
local instance rankSixFourFourBudgetDecidableEq : DecidableEq FourTimesFourKernel :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))

private def fourFourRankSixNormPairBudget : Fin 16 → ℕ :=
  ![64, 32, 16, 32, 16, 32, 8, 4, 32, 16, 32, 8, 32, 8, 4, 16]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fourFourRankSixNormPair_card_le (i : Fin 16) :
    Fintype.card {v : FourTimesFourKernel × FourTimesFourKernel // fourFourNormPair i v} ≤
      fourFourRankSixNormPairBudget i := by
  fin_cases i <;> decide +kernel

private def fourFourRankSixFastCoupledBound (w : Fin 6 → Fin 16) : ℕ :=
  (∏ j : FourFourRankSixActive w, Fintype.card (FourFourRankSixActiveDatum w j)) *
    ((fourFourRankSixNormPairBudget (w 0)) ^ Fintype.card (FourFourRankSixPassive w) *
      (∏ p : FourFourRankSixOtherSwap w, Fintype.card (FourFourRankSixSwapDatum w p)))

private theorem fourFourRankSixFastCoupledBound_ge (w : Fin 6 → Fin 16) (hw : w 0 ≠ 0) :
    fourFourRankSixCoupledBound w hw ≤ fourFourRankSixFastCoupledBound w := by
  have hcard (j : FourFourRankSixPassive w) :
      Fintype.card (FourFourRankSixPassiveDatum w hw j) ≤ fourFourRankSixNormPairBudget (w 0) := by
    let f (v : FourFourRankSixPassiveDatum w hw j) :
        {v : FourTimesFourKernel × FourTimesFourKernel // fourFourNormPair (w 0) v} :=
      ⟨v.val, by
        have h₁ := v.property.2.1
        have h₂ := v.property.2.2
        change fourFourRankSixSwapAllowed w (fourFourRankSixFirstSwap w hw j) v.val.2 at h₁
        change fourFourRankSixSwapAllowed w ⟨(0, j.val),
          (fourFourRankSixFirstSwap w hw j).property⟩ v.val.2 at h₁
        simp only [fourFourRankSixSwapAllowed, hw, ite_false, j.property, ite_true] at h₁
        exact ⟨h₁, h₂⟩⟩
    have hinj : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun v : {v : FourTimesFourKernel × FourTimesFourKernel //
        fourFourNormPair (w 0) v} => v.val) h
    exact (Fintype.card_le_of_injective f hinj).trans (fourFourRankSixNormPair_card_le (w 0))
  have hprod :
      (∏ j : FourFourRankSixPassive w, Fintype.card (FourFourRankSixPassiveDatum w hw j)) ≤
      fourFourRankSixNormPairBudget (w 0) ^ Fintype.card (FourFourRankSixPassive w) := by
    calc
      _ ≤ ∏ _ : FourFourRankSixPassive w, fourFourRankSixNormPairBudget (w 0) :=
        Finset.prod_le_prod fun j _ => hcard j
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hprod)

private def fourFourRankSixHigherFastExponent : Fin 66 → ℕ :=
  ![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    46, 45, 35, 48, 42, 42, 31, 37, 31, 45, 37, 31, 37, 31, 42, 42, 48,
    45, 35, 46, 37, 31, 37, 42, 48, 46, 35, 35, 37, 42, 40, 31, 30, 35, 35,
    36, 42, 36, 42, 36, 34, 38, 36, 39, 33, 31, 33, 31, 38, 42, 35]

private def fourFourRankSixHigherFastBudget (j : Fin 66) : ℕ :=
  if 2 ≤ fourFourActionRowRank j then 2 ^ fourFourRankSixHigherFastExponent j else 0

private theorem fourFourRankSixFastRow_first (j : Fin 66) : fourFourRankSixActionRowBasis j 0 ≠ 0 :=
  (by decide +kernel : ∀ i : Fin 66, fourFourRankSixActionRowBasis i 0 ≠ 0) j

private theorem fourFourRankSixFastRow_prefix (r : Fin 66) (p : ElementarySwapPosition (Fin 6)) :
    fourFourRankSixActionRowBasis r p.val.1 = 0 → fourFourRankSixActionRowBasis r p.val.2 = 0 :=
  (by decide +kernel : ∀ (j : Fin 66) (q : ElementarySwapPosition (Fin 6)),
    fourFourRankSixActionRowBasis j q.val.1 = 0 → fourFourRankSixActionRowBasis j q.val.2 = 0) r p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fourFourRankSixHigherFastBudget_checked (j : Fin 66) :
    2 ≤ fourFourActionRowRank j →
      fourFourRankSixFastCoupledBound (fourFourRankSixActionRowBasis j) ≤ fourFourRankSixHigherFastBudget j := by
  fin_cases j <;> decide +kernel

private theorem gWith_order1024_four_four_higher_action_fast_cover_le (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ E : FiniteGrp.{0}, Nat.card E = 1024 → P E →
      ∃ j, 2 ≤ fourFourActionRowRank j ∧ FourFourRankSixActionChart (fourFourRankSixActionRowBasis j) E) :
    gWith P 1024 ≤ 1204258363932672 := by
  let F (j : Fin 66) (E : FiniteGrp.{0}) :=
    2 ≤ fourFourActionRowRank j ∧ FourFourRankSixActionChart (fourFourRankSixActionRowBasis j) E
  have hsum := Higman.gWith_le_sum_of_order_cover F (n := 1024) hcover
  have hrow (j : Fin 66) : gWith (F j) 1024 ≤ fourFourRankSixHigherFastBudget j := by
    by_cases hj : 2 ≤ fourFourActionRowRank j
    · have hsub : gWith (F j) 1024 ≤ gWith (FourFourRankSixActionChart (fourFourRankSixActionRowBasis j)) 1024 :=
        Higman.gWith_le_of_order_cover (fun _ _ h => h.2)
      exact hsub.trans ((gWith_fourFour_rankSix_coupled_chart_le (fourFourRankSixActionRowBasis j)
        (fourFourRankSixFastRow_first j) (fourFourRankSixFastRow_prefix j)).trans
          ((fourFourRankSixFastCoupledBound_ge _ _).trans (fourFourRankSixHigherFastBudget_checked j hj)))
    · have hempty : classesWith (F j) 1024 = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨E, ⟨_, hE⟩, _⟩
        exact hj hE.1
      change (classesWith (F j) 1024).ncard ≤ _
      rw [hempty, Set.ncard_empty]
      exact Nat.zero_le _
  exact hsum.trans ((Finset.sum_le_sum fun j _ => hrow j).trans (by decide +kernel))

private def fourFourRankSixSingleAction (i : Fin 16) (j : Fin 6) : Fin 16 :=
  if j = 0 then i else 0

private theorem fourFourRankSixSingleAction_prefix (i : Fin 16) (p : ElementarySwapPosition (Fin 6)) :
    fourFourRankSixSingleAction i p.val.1 = 0 → fourFourRankSixSingleAction i p.val.2 = 0 := by
  intro _
  have hj : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
  simp [fourFourRankSixSingleAction, hj]

private theorem fourFourRankSixSingleAction_one_le :
    gWith (FourFourRankSixActionChart (fourFourRankSixSingleAction 1)) 1024 ≤ 2 ^ 47 :=
  (gWith_fourFour_rankSix_coupled_chart_le (fourFourRankSixSingleAction 1) (by decide +kernel)
    (fourFourRankSixSingleAction_prefix 1)).trans
      ((fourFourRankSixFastCoupledBound_ge _ _).trans (by decide +kernel))

private theorem fourFourRankSixSingleAction_nine_le :
    gWith (FourFourRankSixActionChart (fourFourRankSixSingleAction 9)) 1024 ≤ 2 ^ 42 :=
  (gWith_fourFour_rankSix_coupled_chart_le (fourFourRankSixSingleAction 9) (by decide +kernel)
    (fourFourRankSixSingleAction_prefix 9)).trans
      ((fourFourRankSixFastCoupledBound_ge _ _).trans (by decide +kernel))

private def RankSixFourFourFrattiniIndexTwo (P : FiniteGrp.{0}) : Prop :=
  RankSixFourFourNoncentralFrattini P ∧ (centralizer (frattini P : Set P)).index = 2

private theorem order1024_rank_six_four_four_frattini_index_two_le :
    gWith RankSixFourFourFrattiniIndexTwo 1024 ≤ 145135534866432 := by
  let F (i : Fin 2) := FourFourRankSixActionChart (fourFourRankSixSingleAction (if i = 0 then 1 else 9))
  have hsum := Higman.gWith_le_sum_of_order_cover F (P := RankSixFourFourFrattiniIndexTwo)
    (n := 1024) (fun P hP hr => by
      obtain ⟨i, S, x, hi, hword, ha, hp⟩ := rank_six_four_four_two_cyclic_charts P hP hr.1 hr.2
      have hchart : FourFourRankSixActionChart (fourFourRankSixSingleAction i) P := by
        refine ⟨S, x, hword, fun j => ?_⟩
        by_cases hj : j = 0
        · subst j
          exact ha
        · simpa only [fourFourRankSixSingleAction, ite_eq_right hj, fourTimesFourAut_zero] using hp j hj
      rcases hi with rfl | rfl
      · exact ⟨0, hchart⟩
      · exact ⟨1, hchart⟩)
  refine hsum.trans ?_
  rw [Fin.sum_univ_two]
  have h₀ : gWith (F 0) 1024 ≤ 2 ^ 47 := fourFourRankSixSingleAction_one_le
  have h₁ : gWith (F 1) 1024 ≤ 2 ^ 42 := fourFourRankSixSingleAction_nine_le
  exact Nat.add_le_add h₀ h₁

private def RankSixFourFourFrattiniHigherAction (P : FiniteGrp.{0}) : Prop :=
  RankSixFourFourNoncentralFrattini P ∧ (centralizer (frattini P : Set P)).index ≠ 2

private theorem order1024_rank_six_four_four_frattini_higher_action_le :
    gWith RankSixFourFourFrattiniHigherAction 1024 ≤ 1204258363932672 := by
  apply gWith_order1024_four_four_higher_action_fast_cover_le
  rintro P hP ⟨⟨hr, hK, hn⟩, hi⟩
  obtain ⟨j, S, x, hcard, hker, hchart, hact⟩ :=
    rank_six_four_times_four_action_chart_cover P hP hr hK hn
  have hidx : (centralizer (frattini P : Set P)).index = 2 ^ fourFourActionRowRank j := by
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hker] at hcard
    exact hcard
  have hj : 2 ≤ fourFourActionRowRank j := by
    have hpos := (fourFourActionRowRank_range j).1
    by_contra! h
    have he : fourFourActionRowRank j = 1 := by omega
    rw [he] at hidx
    exact hi hidx
  exact ⟨j, hj, S, x, hchart, hact⟩

/-- The rank-six count for noncentral C4 × C4 Frattini kernels at order 1024. -/
theorem order1024_rank_six_four_four_noncentral_frattini_le :
    gWith RankSixFourFourNoncentralFrattini 1024 ≤ 1349393898799104 := by
  let F (i : Fin 2) := if i = 0 then RankSixFourFourFrattiniIndexTwo
    else RankSixFourFourFrattiniHigherAction
  have hsum := Higman.gWith_le_sum_of_order_cover F (P := RankSixFourFourNoncentralFrattini)
    (n := 1024) (fun P _ h => by
      by_cases hi : (centralizer (frattini P : Set P)).index = 2
      · exact ⟨0, h, hi⟩
      · exact ⟨1, h, hi⟩)
  refine hsum.trans ?_
  rw [Fin.sum_univ_two]
  have hc : gWith (F 0) 1024 ≤ 145135534866432 := order1024_rank_six_four_four_frattini_index_two_le
  have hh : gWith (F 1) 1024 ≤ 1204258363932672 := order1024_rank_six_four_four_frattini_higher_action_le
  exact Nat.add_le_add hc hh

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_six_four_four_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_six_four_four_noncentral_frattini_le
