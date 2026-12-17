module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.Rank

public import Erdos1160.BinaryIndexTwoParents
import all Erdos1160.BinaryIndexTwoParents
import Erdos1160.CentralFrattiniRankCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.NormalThreeRankCount
import Erdos1160.NormalSylowTwoClassTwoRankBudget
import all Erdos1160.Order24576RankReduction
import Erdos1160.Order24576Count
import Erdos1160.RankClassTwoPositiveQuotient
import Erdos1160.RankFourChildDepthHistogram

/-! # A rank recurrence for binary groups -/

@[expose] public section

open Finset

namespace Erdos1160.BinaryParents

/-- Rank-by-rank upper bounds at one binary exponent. -/
def RanksAt (a : ℕ) (R : ℕ → ℕ) : Prop :=
  ∀ d, d ≤ a → gWith (fun G => Group.rank G = d) (2 ^ a) ≤ R d

/-- Low ranks use a positive quotient. Rank four uses the child histogram.
Higher ranks use index-two parents and the third-layer bound. -/
private noncomputable def rankStep (a : ℕ) (R : ℕ → ℕ) (d : ℕ) : ℕ :=
  if d < 4 then R d * 2 ^ ((d + 1).choose 2 + (a - 2 - d) * d)
  else if d = 4 then ∑ j : Fin 68, ((RankFourChildKeys.dimensionHistogram j).map
    (fun p => p.2 * rankFourDepthWeight (a - 7) p.1)).sum
  else centralFrattiniRankBound a d + (parentCap a d (R (d - 1)) + residualCap a d)

set_option maxHeartbeats 800000 in
private theorem rank_step {a : ℕ} {R : ℕ → ℕ} (ha : 7 ≤ a) (hR : RanksAt (a - 1) R) :
    RanksAt a (rankStep a R) := by
  intro d hd
  unfold rankStep
  split
  · have h := rank_two_group_classes_le_positive_quotient_mul d (a - 2 - d) 1
    rw [show d + (a - 2 - d + 1) = a - 1 by omega, show a - 1 + 1 = a by omega,
      show (1 : ℕ).choose 2 = 0 by decide, Nat.mul_zero, Nat.add_zero, Nat.one_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (hR d (by omega)))
  split
  · subst d
    have h := RankFourChildKeys.rank_four_le_depth_histogram (a - 7)
    rw [show 6 + (a - 7 + 1) = a by omega] at h
    exact h
  exact binary_rank_le a d _ _ (by omega) hd
    ((Higman.gWith_le_of_order_cover (fun _ _ h => h.1)).trans (hR (d - 1) (by omega)))
    (residual_le a d (by omega) (by omega))

private noncomputable def ranksThirteen := binaryRankCap (2 ^ 140)

private theorem ranks_thirteen : RanksAt 13 ranksThirteen :=
  fun d hd => rank_classes_le _ order8192_exceptional_le d hd

private theorem ranks_fourteen : RanksAt 14 (rankStep 14 ranksThirteen) :=
  rank_step (by decide) ranks_thirteen

private theorem ranks_fifteen : RanksAt 15 (rankStep 15 (rankStep 14 ranksThirteen)) :=
  rank_step (by decide) ranks_fourteen

end Erdos1160.BinaryParents
