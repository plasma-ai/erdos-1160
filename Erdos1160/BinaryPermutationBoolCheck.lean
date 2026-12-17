module

public import Erdos1160.BinaryPermutationChart

import Mathlib.Data.List.FinRange

/-!
# Boolean checks on packed triangular presentations
-/

@[expose] public section

open scoped commutatorElement

namespace Erdos1160.BinaryPermutationChart

variable {n : ℕ}

def allPoints (n : ℕ) (f : Point n → Bool) : Bool :=
  (List.finRange (2 ^ n)).all f

private theorem allPoints_iff {f : Point n → Bool} : allPoints n f = true ↔ ∀ x, f x = true := by
  change ((List.finRange (2 ^ n)).all f = true) ↔ ∀ x : Fin (2 ^ n), f x = true
  constructor
  · intro h x
    exact List.all_eq_true.mp h x (List.mem_finRange x)
  · intro h
    exact List.all_eq_true.mpr (fun x _ => h x)

/-- Apply a normal word directly to a point in the packed chart. -/
def wordPoint (c : BinaryPermutationChart n) (u : ℕ) : ℕ → Point n → Point n
  | 0, x => x
  | k + 1, x =>
    if h : k < n then
      if u.testBit k then wordPoint c u k (entry n (c.generator ⟨k, h⟩) x) else wordPoint c u k x
    else wordPoint c u k x

private theorem wordPoint_eq (c : BinaryPermutationChart n) (h : c.InversesChecked) (u k : ℕ) (x : Point n) :
    c.wordPoint u k x = word (c.gen h) u k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [wordPoint, word]
    split
    · split
      · exact ih _
      · exact ih _
    · exact ih _

/-- Check the left and right inverse identities for the packed labels. -/
def inversesBool (c : BinaryPermutationChart n) : Bool :=
  (List.finRange n).all fun j => allPoints n fun x =>
    (entry n (c.inverse j) (entry n (c.generator j) x)).val == x.val &&
    (entry n (c.generator j) (entry n (c.inverse j) x)).val == x.val

/-- Check squares using point evaluations of the two words. -/
def squaresBool (c : BinaryPermutationChart n) : Bool :=
  (List.finRange n).all fun j => allPoints n fun x =>
    (entry n (c.generator j) (entry n (c.generator j) x)).val ==
      (c.wordPoint (c.squareWord j) j.val x).val

/-- Check the commutator relations using packed label operations. -/
def commutatorsBool (c : BinaryPermutationChart n) : Bool :=
  (List.finRange n).all fun a => (List.finRange a.val).all fun b =>
    let b' : Fin n := Fin.castLE a.isLt.le b
    allPoints n fun x =>
      (entry n (c.generator a) (entry n (c.generator b') (entry n (c.inverse a) (entry n (c.inverse b') x)))).val ==
        (c.wordPoint (c.commutatorWord a b') a.val x).val

/-- Check that the normal words reach all labels at point zero. -/
def orbitBool (c : BinaryPermutationChart n) : Bool :=
  allPoints n fun x => (c.wordPoint x.val n (origin n)).val == x.val

theorem inverses_of_bool (c : BinaryPermutationChart n) (h : c.inversesBool = true) : c.InversesChecked := by
  simp only [inversesBool, List.all_eq_true, List.mem_finRange, true_implies, allPoints_iff,
    Bool.and_eq_true, beq_iff_eq] at h
  exact fun j x => ⟨Fin.ext (h j x).1, Fin.ext (h j x).2⟩

theorem squares_of_bool (c : BinaryPermutationChart n) (hi : c.InversesChecked)
    (h : c.squaresBool = true) : c.SquaresChecked hi := by
  simp only [squaresBool, List.all_eq_true, List.mem_finRange, true_implies, allPoints_iff, beq_iff_eq] at h
  intro j x
  rw [← wordPoint_eq c hi, pow_two]
  exact Fin.ext (h j x)

theorem commutators_of_bool (c : BinaryPermutationChart n) (hi : c.InversesChecked)
    (h : c.commutatorsBool = true) : c.CommutatorsChecked hi := by
  simp only [commutatorsBool, List.all_eq_true, List.mem_finRange, true_implies, allPoints_iff, beq_iff_eq] at h
  intro a b x hb
  have hh := h a (⟨b.val, hb⟩ : Fin a.val) x
  rw [← wordPoint_eq c hi, commutatorElement_def]
  exact Fin.ext hh

theorem orbit_of_bool (c : BinaryPermutationChart n) (hi : c.InversesChecked)
    (h : c.orbitBool = true) : c.OrbitChecked hi := by
  simp only [orbitBool, allPoints_iff, beq_iff_eq] at h
  intro x
  rw [← wordPoint_eq c hi]
  exact Fin.ext (h x)

end Erdos1160.BinaryPermutationChart
