module

public import Erdos1160.RankFourGrowthForm

/-!
# Finite support for the weighted rank-four count

The computational lists sum each nonzero packed assignment once.
A five-coordinate accounting identifies the exact remaining contribution.
-/

@[expose] public section

open Finset

namespace Erdos1160.RankFourGrowthForms

/-- The packed nonzero assignments of a root chart. -/
def nonzeroAssignments (forms : RankFourGrowthForms) : Finset ℕ :=
  ⟨List.range' 1 (2 ^ forms.dimension - 1), List.nodup_range'⟩

theorem mem_nonzeroAssignments (forms : RankFourGrowthForms) (a : ℕ) :
    a ∈ forms.nonzeroAssignments ↔ a ≠ 0 ∧ a < 2 ^ forms.dimension := by
  change a ∈ List.range' 1 (2 ^ forms.dimension - 1) ↔ _
  rw [List.mem_range'_1]
  have h := Nat.two_pow_pos forms.dimension
  omega

theorem sum_weight_nonzeroAssignments (forms : RankFourGrowthForms) :
    ∑ a ∈ forms.nonzeroAssignments, forms.weight a = forms.totalWeight := by
  change ((List.range' 1 (2 ^ forms.dimension - 1)).map forms.weight).sum = _
  rw [List.sum_eq_foldl_nat, List.foldl_map]
  rfl

/-- Read the removal flag for either the line or a marked generator. -/
def removesCoordinate (p : Fin 4 → Bool) (line : Bool) : Option (Fin 4) → Bool
  | none => line
  | some i => p i

/-- The square and marked commutator coordinates retained in the upper bound. -/
def keptCoordinates (forms : RankFourGrowthForms) (a : ℕ) : Finset (Option (Fin 4)) :=
  univ.filter fun j => !(removesCoordinate (forms.removesMarked a) (forms.removesLine a) j)

private def fourFlags (a b c d : Bool) (i : Fin 4) : Bool :=
  if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c else d

private theorem card_retained_flags (p : Fin 4 → Bool) (line : Bool) :
    ((univ : Finset (Option (Fin 4))).filter (fun j => !(removesCoordinate p line j))).card - 1 =
      4 - ((List.finRange 4).countP p + if line then 1 else 0) := by
  let a := p 0
  let b := p 1
  let c := p 2
  let d := p 3
  have hp : p = fourFlags a b c d := by
    funext i
    fin_cases i <;> rfl
  rw [hp]
  clear hp
  generalize a = a'
  generalize b = b'
  generalize c = c'
  generalize d = d'
  cases a' <;> cases b' <;> cases c' <;> cases d' <;> cases line <;> decide

theorem growthBound_eq_keptCoordinates (forms : RankFourGrowthForms) (a : ℕ) :
    forms.childDimension a =
      if forms.hasCentralSquare a then forms.dimension
      else forms.dimension + ((forms.keptCoordinates a).card - 1) := by
  unfold childDimension growthBound keptCoordinates
  rw [card_retained_flags]
  split
  · exact Nat.add_zero _
  · rfl

end Erdos1160.RankFourGrowthForms
