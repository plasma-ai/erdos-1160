module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin

/-!
# Rooted color refinement for directed graphs on twenty-one vertices
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The current color and the two encoded multisets of neighboring colors. -/
def cayley21Signature (adj : Fin 21 → Fin 21 → Bool) (color : Fin 21 → ℕ)
    (v : Fin 21) : ℕ × ℕ × ℕ :=
  (color v, ∑ w, if adj v w then 5 ^ color w else 0,
    ∑ w, if adj w v then 5 ^ color w else 0)

/-- Label a vertex with the index of the first matching signature. -/
def cayley21Refine (adj : Fin 21 → Fin 21 → Bool) (color : Fin 21 → ℕ) :
    Fin 21 → ℕ :=
  let signatures := Array.ofFn (cayley21Signature adj color)
  fun v => signatures.toList.idxOf (cayley21Signature adj color v)

/-- Iterate refinement from any given set of initial colors. -/
def cayley21ColorsFrom (adj : Fin 21 → Fin 21 → Bool) (seed : Fin 21 → ℕ) :
    ℕ → Fin 21 → ℕ
  | 0 => seed
  | n + 1 => cayley21Refine adj (cayley21ColorsFrom adj seed n)

/-- Iterate refinement with vertex zero initially distinguished. -/
def cayley21Colors (adj : Fin 21 → Fin 21 → Bool) (rounds : ℕ) : Fin 21 → ℕ :=
  cayley21ColorsFrom adj (fun v => if v = 0 then 0 else 1) rounds

/-- A list is a union of color classes if no inside color occurs outside it. -/
def cayley21IsColorBlock (color : Fin 21 → ℕ) (block : List (Fin 21)) : Bool :=
  let outside := (List.finRange 21).filter fun v => !block.contains v
  block.all fun v => outside.all fun w => color v != color w

end Erdos1160
