module

public import Erdos1160.RankFiveMixedSixteenInversionNormalize
public import Erdos1160.RankFiveMixedSixteenProjectedChart
public import Erdos1160.RankFiveMixedSixteenTopCharts
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Data.Fin.VecNotation

/-!
# Combining the rank-five mixed abelian Frattini counts
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

/-- A fixed marked two-row projected action. -/
def RankFiveFourTwoTwoProjectedAction (α : Fin 5 → MulAut InversionMixedKernelSixteen)
    (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension InversionMixedKernelSixteen P RankFiveInversionBinaryQuotient)
    (x : Fin 5 → P), Function.Bijective (elementaryExtensionWord S x) ∧
    ∀ i, S.conjAct (x i) = α i

private theorem projected_actions_classes_le {I : Type} [Fintype I] (hI : Nat.card I ≤ 80)
    (actions : I → Fin 5 → MulAut InversionMixedKernelSixteen)
    (ha : ∀ j i a, (actions j i a).toAdd.2 0 = a.toAdd.2 0 + rankFiveMixedProjectedRead i a) :
    gWith (fun P => ∃ j, RankFiveFourTwoTwoProjectedAction (actions j) P) 512 ≤ 343597383680 := by
  have h := Higman.gWith_le_sum_of_order_cover (fun j => RankFiveFourTwoTwoProjectedAction (actions j))
    (n := 512) (fun _ _ h => h)
  have hcount (j : I) : gWith (RankFiveFourTwoTwoProjectedAction (actions j)) 512 ≤ 2 ^ 32 :=
    gWith_rank_five_mixed_sixteen_projected_chart_le _ _ _ (ha j) (fun _ _ h => h)
  calc
    _ ≤ ∑ j : I, gWith (RankFiveFourTwoTwoProjectedAction (actions j)) 512 := h
    _ ≤ ∑ _j : I, 2 ^ 32 := Finset.sum_le_sum fun j _ => hcount j
    _ = Nat.card I * 2 ^ 32 := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hI

/-- The rank-five mixed kernel count from its three action-chart covers. -/
theorem gWith_rank_five_four_two_two_frattini_le_of_action_cover {I : Type} [Fintype I]
    (P : FiniteGrp.{0} → Prop) (hI : Nat.card I ≤ 80)
    (actions : I → Fin 5 → MulAut InversionMixedKernelSixteen)
    (ha : ∀ j i a, (actions j i a).toAdd.2 0 = a.toAdd.2 0 + rankFiveMixedProjectedRead i a)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = 512 → P E →
      RankFiveMixedSixteenInvertingFrattini E ∨ RankFiveMixedSixteenTopCharts E ∨
        ∃ j, RankFiveFourTwoTwoProjectedAction (actions j) E) :
    gWith P 512 ≤ 672430817280 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop := ![RankFiveMixedSixteenInvertingFrattini,
    RankFiveMixedSixteenTopCharts, fun E => ∃ j, RankFiveFourTwoTwoProjectedAction (actions j) E]
  have h := Higman.gWith_le_sum_of_order_cover F (P := P) (n := 512) (fun E hE hPE => by
    rcases hP E hE hPE with hi | ht | hp
    · exact ⟨0, hi⟩
    · exact ⟨1, ht⟩
    · exact ⟨2, hp⟩)
  refine h.trans ?_
  rw [Fin.sum_univ_three]
  have h₀ : gWith (F 0) 512 ≤ 2 ^ 38 := order512_rank_five_mixed_sixteen_inverting_frattini_le
  have h₁ : gWith (F 1) 512 ≤ 53955526656 := gWith_rank_five_mixed_sixteen_top_charts_le 512
  have h₂ : gWith (F 2) 512 ≤ 343597383680 := projected_actions_classes_le hI actions ha
  exact (Nat.add_le_add (Nat.add_le_add h₀ h₁) h₂).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_five_four_two_two_frattini_le_of_action_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_five_four_two_two_frattini_le_of_action_cover
