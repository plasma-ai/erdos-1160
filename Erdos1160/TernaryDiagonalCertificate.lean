module

public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Simultaneous diagonalization over the field with three elements

A finite certificate verifies that two commuting involutions on the
ternary plane share a basis of eigenvectors.
-/

@[expose] public section

namespace Erdos1160

abbrev TernaryPlane := ZMod 3 × ZMod 3

abbrev TernaryColumns := TernaryPlane × TernaryPlane

def ternaryColumnsApply (a : TernaryColumns) (x : TernaryPlane) : TernaryPlane :=
  x.1 • a.1 + x.2 • a.2

def ternaryColumnsId : TernaryColumns := ((1, 0), (0, 1))

def ternaryColumnsComp (a b : TernaryColumns) : TernaryColumns :=
  (ternaryColumnsApply a b.1, ternaryColumnsApply a b.2)

def ternaryFirstDiag (i : Fin 3) : TernaryColumns :=
  if i = 0 then ((1, 0), (0, 1))
  else if i = 1 then ((-1, 0), (0, -1))
  else ((1, 0), (0, -1))

def ternarySecondDiag (i : Fin 4) : TernaryColumns :=
  if i = 0 then ((1, 0), (0, 1))
  else if i = 1 then ((1, 0), (0, -1))
  else if i = 2 then ((-1, 0), (0, 1))
  else ((-1, 0), (0, -1))

private def ternaryDet (s : TernaryColumns) : ZMod 3 :=
  s.1.1 * s.2.2 - s.2.1 * s.1.2

private theorem ternaryColumns_eq_zero_of_det_ne_zero :
    ∀ s : TernaryColumns, ternaryDet s ≠ 0 →
      ∀ x : TernaryPlane, ternaryColumnsApply s x = 0 → x = 0 := by
  decide +kernel

-- One normalized nonzero vector on each of the four lines in the plane.
private def ternaryLineVector (i : Fin 4) : TernaryPlane :=
  if i = 0 then (1, 0)
  else if i = 1 then (0, 1)
  else if i = 2 then (1, 1)
  else (1, -1)

set_option maxHeartbeats 0 in
set_option synthInstance.maxSize 512 in
set_option maxRecDepth 10000 in
private theorem ternary_diagonal_search :
    ∀ a : TernaryColumns, ternaryColumnsComp a a = ternaryColumnsId →
      ∀ b : TernaryColumns, ternaryColumnsComp b b = ternaryColumnsId →
        ternaryColumnsComp a b = ternaryColumnsComp b a →
        ∃ u v : Fin 4, ∃ i : Fin 3, ∃ j : Fin 4,
          let s : TernaryColumns := (ternaryLineVector u, ternaryLineVector v)
          ternaryDet s ≠ 0 ∧
          ternaryColumnsComp a s = ternaryColumnsComp s (ternaryFirstDiag i) ∧
          ternaryColumnsComp b s = ternaryColumnsComp s (ternarySecondDiag j) := by
  decide +kernel

/-- Two commuting involutions admit a shared eigenbasis. The first involution
has three possible diagonal forms after ordering the basis vectors. -/
theorem exists_ternary_simultaneous_diagonal_columns
    (a b : TernaryColumns)
    (ha : ternaryColumnsComp a a = ternaryColumnsId)
    (hb : ternaryColumnsComp b b = ternaryColumnsId)
    (hc : ternaryColumnsComp a b = ternaryColumnsComp b a) :
    ∃ i : Fin 3, ∃ j : Fin 4, ∃ s : TernaryColumns,
      (∀ x : TernaryPlane, ternaryColumnsApply s x = 0 → x = 0) ∧
      ternaryColumnsComp a s = ternaryColumnsComp s (ternaryFirstDiag i) ∧
      ternaryColumnsComp b s = ternaryColumnsComp s (ternarySecondDiag j) := by
  obtain ⟨u, v, i, j, hs, hsa, hsb⟩ := ternary_diagonal_search a ha b hb hc
  exact ⟨i, j, (ternaryLineVector u, ternaryLineVector v),
    ternaryColumns_eq_zero_of_det_ne_zero _ hs, hsa, hsb⟩

end Erdos1160

/-- info: 'Erdos1160.exists_ternary_simultaneous_diagonal_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_ternary_simultaneous_diagonal_columns
