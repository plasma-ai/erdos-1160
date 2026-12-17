module

public import Erdos1160.FourFourActionRows
public import Erdos1160.FourTimesFourRankFiveCoupledCount
import all Erdos1160.FourTimesFourFrattiniAction
import all Erdos1160.FourTimesFourRankFiveChartCount
import all Erdos1160.FourTimesFourRankFiveCoupledCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# A factored budget for the higher-rank C4 × C4 action charts

For a passive square and its first swap, count the norm equation for
each first action once. The row budget uses this common bound at
every passive position.
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

local instance fourFourHigherFastFintype : Fintype FourTimesFourKernel :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 4))
local instance fourFourHigherFastDecidableEq : DecidableEq FourTimesFourKernel :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))

private def fourFourNormPair (i : Fin 16) (v : FourTimesFourKernel × FourTimesFourKernel) : Prop :=
  fourFourSwapRep i v.2 ∧ fourTimesFourAut i v.1 = v.2 ^ 2 * v.1

private instance (i : Fin 16) (v : FourTimesFourKernel × FourTimesFourKernel) :
    Decidable (fourFourNormPair i v) := by
  unfold fourFourNormPair
  infer_instance

private def fourFourNormPairBudget : Fin 16 → ℕ :=
  ![64, 32, 32, 32, 32, 32, 16, 16, 32, 16, 32, 16, 32, 16, 16, 32]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fourFourNormPair_card_le (i : Fin 16) :
    Fintype.card {v : FourTimesFourKernel × FourTimesFourKernel // fourFourNormPair i v} ≤
      fourFourNormPairBudget i := by
  fin_cases i <;> decide +kernel

private def fourFourFastCoupledBound (w : Fin 5 → Fin 16) : ℕ :=
  (∏ j : FourFourActive w, Fintype.card (FourFourActiveDatum w j)) *
    ((fourFourNormPairBudget (w 0)) ^ Fintype.card (FourFourPassive w) *
      (∏ p : FourFourOtherSwap w, Fintype.card (FourFourSwapDatum w p)))

private theorem fourFourFastCoupledBound_ge (w : Fin 5 → Fin 16) (hw : w 0 ≠ 0) :
    fourFourCoupledBound w hw ≤ fourFourFastCoupledBound w := by
  have hcard (j : FourFourPassive w) :
      Fintype.card (FourFourPassiveDatum w hw j) ≤ fourFourNormPairBudget (w 0) := by
    let f (v : FourFourPassiveDatum w hw j) :
        {v : FourTimesFourKernel × FourTimesFourKernel // fourFourNormPair (w 0) v} :=
      ⟨v.val, by
        have h₁ := v.property.2.1
        have h₂ := v.property.2.2
        change fourFourSwapAllowed w (fourFourFirstSwap w hw j) v.val.2 at h₁
        change fourFourSwapAllowed w ⟨(0, j.val),
          (fourFourFirstSwap w hw j).property⟩ v.val.2 at h₁
        simp only [fourFourSwapAllowed, hw, ite_false, j.property, ite_true] at h₁
        exact ⟨h₁, h₂⟩⟩
    have hinj : Function.Injective f := by
      intro a b h
      apply Subtype.ext
      exact congrArg (fun v : {v : FourTimesFourKernel × FourTimesFourKernel //
        fourFourNormPair (w 0) v} => v.val) h
    exact (Fintype.card_le_of_injective f hinj).trans (fourFourNormPair_card_le (w 0))
  have hprod :
      (∏ j : FourFourPassive w, Fintype.card (FourFourPassiveDatum w hw j)) ≤
      fourFourNormPairBudget (w 0) ^ Fintype.card (FourFourPassive w) := by
    calc
      _ ≤ ∏ _ : FourFourPassive w, fourFourNormPairBudget (w 0) :=
        Finset.prod_le_prod fun j _ => hcard j
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hprod)

private def fourFourHigherFastExponent : Fin 66 → ℕ :=
  ![
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 33, 35, 27, 35, 33, 33, 27,
    29, 27, 35, 29, 27, 29, 27, 33, 33, 35, 35,
    27, 33, 29, 27, 29, 33, 35, 33, 27, 27, 29,
    33, 31, 27, 26, 27, 27, 27, 32, 27, 32, 27,
    25, 28, 27, 30, 27, 25, 27, 25, 28, 32, 25]

private def fourFourHigherFastBudget (j : Fin 66) : ℕ :=
  if 2 ≤ fourFourActionRowRank j then 2 ^ fourFourHigherFastExponent j else 0

private theorem fourFourFastRow_first (j : Fin 66) : fourFourActionRowBasis j 0 ≠ 0 :=
  (by decide +kernel : ∀ i : Fin 66, fourFourActionRowBasis i 0 ≠ 0) j

private theorem fourFourFastRow_prefix (r : Fin 66) (p : ElementarySwapPosition (Fin 5)) :
    fourFourActionRowBasis r p.val.1 = 0 → fourFourActionRowBasis r p.val.2 = 0 :=
  (by decide +kernel : ∀ (j : Fin 66) (q : ElementarySwapPosition (Fin 5)),
    fourFourActionRowBasis j q.val.1 = 0 → fourFourActionRowBasis j q.val.2 = 0) r p

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fourFourHigherFastBudget_checked (j : Fin 66) :
    2 ≤ fourFourActionRowRank j →
      fourFourFastCoupledBound (fourFourActionRowBasis j) ≤ fourFourHigherFastBudget j := by
  fin_cases j <;> decide +kernel

private theorem gWith_order512_four_four_higher_action_fast_cover_le (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ E : FiniteGrp.{0}, Nat.card E = 512 → P E →
      ∃ j, 2 ≤ fourFourActionRowRank j ∧ FourFourRankFiveActionChart (fourFourActionRowBasis j) E) :
    gWith P 512 ≤ 305949310976 := by
  let F (j : Fin 66) (E : FiniteGrp.{0}) :=
    2 ≤ fourFourActionRowRank j ∧ FourFourRankFiveActionChart (fourFourActionRowBasis j) E
  have hsum := Higman.gWith_le_sum_of_order_cover F (n := 512) hcover
  have hrow (j : Fin 66) : gWith (F j) 512 ≤ fourFourHigherFastBudget j := by
    by_cases hj : 2 ≤ fourFourActionRowRank j
    · have hsub : gWith (F j) 512 ≤ gWith (FourFourRankFiveActionChart (fourFourActionRowBasis j)) 512 :=
        Higman.gWith_le_of_order_cover (fun _ _ h => h.2)
      exact hsub.trans ((gWith_fourFour_rankFive_coupled_chart_le (fourFourActionRowBasis j)
        (fourFourFastRow_first j) (fourFourFastRow_prefix j)).trans
          ((fourFourFastCoupledBound_ge _ _).trans (fourFourHigherFastBudget_checked j hj)))
    · have hempty : classesWith (F j) 512 = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨E, ⟨_, hE⟩, _⟩
        exact hj hE.1
      change (classesWith (F j) 512).ncard ≤ _
      rw [hempty, Set.ncard_empty]
      exact Nat.zero_le _
  exact hsum.trans ((Finset.sum_le_sum fun j _ => hrow j).trans (by decide +kernel))

end Erdos1160
