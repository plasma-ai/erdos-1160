module

public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card

/-!
# The group-counting function

`g n` counts isomorphism classes of groups of order `n`, exactly as in
Formal Conjectures. `gWith P n` counts only the classes of groups that
satisfy `P`; the solvable and nonsolvable counts split one odd part
in the effective tail.

The code of `g` is copied verbatim from `formal-conjectures`
(`FormalConjectures/ErdosProblems/1160.lean` at commit
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Copyright 2026 The Formal
Conjectures Authors, under the Apache License 2.0). Its docstring is
shortened, and `gWith` is adapted from `g`.
-/

@[expose] public section

namespace Erdos1160

/-- $g(n)$, the number of groups of order $n$ up to isomorphism. The groups are the objects of
`FiniteGrp.{0}`, and two objects are identified when they are isomorphic. -/
noncomputable def g (n : ℕ) : ℕ :=
  (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}).ncard

/-- The number of isomorphism classes of groups of order `n` that satisfy `P`. -/
noncomputable def gWith (P : FiniteGrp.{0} → Prop) (n : ℕ) : ℕ :=
  (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ P G}).ncard

/-- The commutativity predicate on finite groups. -/
def IsAbelian (G : FiniteGrp.{0}) : Prop := ∀ a b : G, a * b = b * a

/-- The odd part of `n`: the quotient of `n` by the largest power of two dividing it. -/
def oddPart (n : ℕ) : ℕ :=
  n / 2 ^ n.factorization 2

end Erdos1160
