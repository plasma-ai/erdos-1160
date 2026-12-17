module

public import Erdos1160.BinaryEchelonCertificate

/-!
# Numerical weights for the marked rank-four growth cases

A form records both its raw column row and its representation in the
free coordinates. The weight calculation uses only the free-coordinate
masks.
-/

@[expose] public section

namespace Erdos1160

/-- A cocycle equation with its free-coordinate projection. -/
structure RankFourGrowthForm where
  row : Nat
  mask : Nat
  selected : List Nat
  deriving Inhabited

/-- The marked forms for one order-sixty-four root. -/
structure RankFourGrowthForms where
  dimension : Nat
  centralSquares : List (Fin 64 × RankFourGrowthForm)
  markedSquares : List (Fin 4 × RankFourGrowthForm)
  markedCommutators : List (Fin 4 × List (Fin 4 × RankFourGrowthForm))
  frattiniSquares : List (Fin 64 × RankFourGrowthForm × List (Fin 4 × RankFourGrowthForm))
  deriving Inhabited

namespace RankFourGrowthForm

/-- The value of the linear form on a packed free-coordinate assignment. -/
def bit (f : RankFourGrowthForm) (dimension assignment : Nat) : Bool :=
  BinaryEchelon.bitParity dimension (assignment &&& f.mask)

end RankFourGrowthForm

namespace RankFourGrowthForms

/-- A square of a central involution contributes the zero-growth case. -/
def hasCentralSquare (forms : RankFourGrowthForms) (assignment : Nat) : Bool :=
  forms.centralSquares.any fun p => p.2.bit forms.dimension assignment

/-- A marked coordinate is removed by its square or by vanishing commutators. -/
def removesMarked (forms : RankFourGrowthForms) (assignment : Nat) (i : Fin 4) : Bool :=
  (forms.markedSquares.any fun p => p.1 == i && p.2.bit forms.dimension assignment) ||
    (forms.markedCommutators.any fun p => p.1 == i &&
      p.2.all (fun q => !(q.2.bit forms.dimension assignment)))

/-- A Frattini involution with a nonzero commutator removes the line coordinate. -/
def removesLine (forms : RankFourGrowthForms) (assignment : Nat) : Bool :=
  forms.frattiniSquares.any fun p => !(p.2.1.bit forms.dimension assignment) &&
    p.2.2.any (fun q => q.2.bit forms.dimension assignment)

/-- The number of possible new coordinates left by the marked forms. -/
def growthBound (forms : RankFourGrowthForms) (assignment : Nat) : Nat :=
  if forms.hasCentralSquare assignment then 0
  else 4 - ((List.finRange 4).countP (forms.removesMarked assignment) +
    if forms.removesLine assignment then 1 else 0)

/-- The child multiplicator dimension used in the count. -/
def childDimension (forms : RankFourGrowthForms) (assignment : Nat) : Nat :=
  forms.dimension + forms.growthBound assignment

/-- The weight for the two remaining central extensions. -/
def weight (forms : RankFourGrowthForms) (assignment : Nat) : Nat :=
  2 ^ (2 * forms.childDimension assignment + 4)

/-- The sum of weights over nonzero normalized cocycle assignments. -/
def totalWeight (forms : RankFourGrowthForms) : Nat :=
  (List.range' 1 (2 ^ forms.dimension - 1)).foldl
    (fun count assignment => count + forms.weight assignment) 0

end RankFourGrowthForms
end Erdos1160
