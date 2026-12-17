module

public import Erdos1160.OrderSixtyFourRootLabelStructure
public import Erdos1160.RankFourGrowthForm

/-!
# Checking the rank-four growth forms

The certificates record the group equations and free-column projections
used by the marked growth count.
-/

@[expose] public section

open Erdos1160.BinaryEchelon Erdos1160.BinaryPivot

namespace Erdos1160

namespace Order128RootChart

/-- The stored label for one of the four marked generators. -/
def rankFourMark (c : Order128RootChart) (hr : c.rank = 4) (i : Fin 4) : Fin 64 :=
  c.generator (Fin.cast hr.symm i)

/-- The row for the factor-set value on an ordered pair of labels. -/
def rankFourValueRow (c : Order128RootChart) (a b : Fin 64) : ℕ :=
  c.labeledColumns.walk (c.wordMul c.rightProducts) a 0 (c.word b)

/-- The additional row reduces to the indicated free mask. -/
def RankFourProjection (c : Order128RootChart) (row : ℕ) (f : RankFourGrowthForm) : Prop :=
  row = f.row ∧
    f.row ^^^ xorWords (selectedPivotRows c.steps f.selected) = embedFreeMask c.free f.mask

instance (c : Order128RootChart) (row : ℕ) (f : RankFourGrowthForm) :
    Decidable (c.RankFourProjection row f) := by
  unfold RankFourProjection
  infer_instance

end Order128RootChart

namespace RankFourGrowthForms

variable (c : Order128RootChart) (hr : c.rank = 4)

/-- Verify every central square, marked square, marked commutator, and
Frattini square and commutator in a row of the growth certificate. -/
def Checked (forms : RankFourGrowthForms) (squareWords : List (Fin 64 × List (Fin 64))) : Prop :=
  let mark := c.rankFourMark hr
  let mul := c.wordMul c.rightProducts
  let row := c.rankFourValueRow
  forms.dimension = c.freeCount ∧
  forms.centralSquares.all (fun p => decide (
    mul p.1 p.1 = 0 ∧ (∀ b, mul p.1 b = mul b p.1) ∧
      c.RankFourProjection (row p.1 p.1) p.2)) = true ∧
  forms.markedSquares.all (fun p => decide (
    mul (mark p.1) (mark p.1) = 0 ∧
      c.RankFourProjection (row (mark p.1) (mark p.1)) p.2)) = true ∧
  forms.markedCommutators.all (fun p => decide (∀ j : Fin 4,
      j = p.1 ∨ p.2.any (fun q => q.1 == j) = true) &&
    p.2.all (fun q => decide (
      mul (mark p.1) (mark q.1) = mul (mark q.1) (mark p.1) ∧
      c.RankFourProjection (row (mark p.1) (mark q.1) ^^^
        row (mark q.1) (mark p.1)) q.2))) = true ∧
  forms.frattiniSquares.all (fun p => decide (
      mul p.1 p.1 = 0 ∧
      (squareWords.any fun q => q.1 == p.1 && c.rootSquaresProduct q.2 == p.1) = true ∧
      c.RankFourProjection (row p.1 p.1) p.2.1) &&
    p.2.2.all (fun q => decide (
      mul p.1 (mark q.1) = mul (mark q.1) p.1 ∧
      c.RankFourProjection (row p.1 (mark q.1) ^^^ row (mark q.1) p.1) q.2))) = true

instance (forms : RankFourGrowthForms) (squareWords : List (Fin 64 × List (Fin 64))) :
    Decidable (forms.Checked c hr squareWords) := by
  unfold Checked
  infer_instance

end RankFourGrowthForms

end Erdos1160
