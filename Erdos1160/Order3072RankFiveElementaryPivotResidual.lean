module

public import Erdos1160.Order3072AbelianRankFiveResidual
public import Erdos1160.RankFiveElementaryPivot

/-!
# Removing marked elementary pivot actions from the abelian rank-five residual
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The part of the abelian rank-five residual outside a supplied list of actual pivot charts. -/
def Order1024AfterElementaryPivots {I : Type*}
    (α : I → Fin 5 → MulAut RankFivePivotKernel) (P : FiniteGrp.{0}) : Prop :=
  Order1024AbelianRankFiveResidual P ∧ ∀ i, ¬ RankFiveElementaryPivotChart (α i) P

/-- Each supplied chart removes its actual realizations at a cost of at most 35 bits. -/
theorem order1024_rankFive_abelian_le_after_elementary_pivots {I : Type*} [Fintype I]
    (α : I → Fin 5 → MulAut RankFivePivotKernel) (hα : ∀ i a, α i 0 a = rankFivePivot a) :
    gWith Order1024AbelianRankFiveResidual 1024 ≤ gWith (Order1024AfterElementaryPivots α) 1024 +
      Fintype.card I * 2 ^ 35 := by
  classical
  let F (i : Option I) := i.elim (Order1024AfterElementaryPivots α) (fun j => RankFiveElementaryPivotChart (α j))
  have hc := Higman.gWith_le_sum_of_order_cover F (P := Order1024AbelianRankFiveResidual) (n := 1024) (by
    intro P _ hp
    by_cases h : ∃ i, RankFiveElementaryPivotChart (α i) P
    · obtain ⟨i, hi⟩ := h
      exact ⟨some i, hi⟩
    · exact ⟨none, hp, fun i hi => h ⟨i, hi⟩⟩)
  rw [Fintype.sum_option] at hc
  refine hc.trans (Nat.add_le_add_left ?_ _)
  calc
    _ ≤ ∑ _i : I, 2 ^ 35 := Finset.sum_le_sum fun i _ => gWith_rankFiveElementaryPivotChart_le _ (hα i) 1024
    _ = _ := by simp

/-- The charged chart count enters the exact order-3072 weighted residual. -/
theorem order3072_le_two_pow67_of_remaining_elementary_pivots {I : Type*} [Fintype I]
    (α : I → Fin 5 → MulAut RankFivePivotKernel) (hα : ∀ i a, α i 0 a = rankFivePivot a)
    (h : 20 * gWith (Order1024UncountedRank 4) 1024 +
      36 * (gWith (Order1024AfterElementaryPivots α) 1024 + Fintype.card I * 2 ^ 35)
        ≤ 6044675416192667336) : g 3072 ≤ 2 ^ 67 := by
  apply order3072_le_two_pow67_of_rankFive_abelian_residual
  have hc := order1024_rankFive_abelian_le_after_elementary_pivots α hα
  omega

end Erdos1160

/-- info: 'Erdos1160.order3072_le_two_pow67_of_remaining_elementary_pivots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3072_le_two_pow67_of_remaining_elementary_pivots
