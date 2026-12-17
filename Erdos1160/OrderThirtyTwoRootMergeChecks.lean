module

public import Erdos1160.OrderThirtyTwoRootMergeData

import all Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderThirtyTwoQuotientRank
import Mathlib.Tactic.FinCases

/-!
# Checking the order-32 root merge witnesses
-/

@[expose] public section

namespace Erdos1160

private abbrev Root := Order32MarkedRootIndex

private def rootState (a : Root) : OrderThirtyTwoState a.1 :=
  order32OrbitRepresentative a.1 a.2

private def label (a : Root) : rootModel a ≃ Fin 32 :=
  orderThirtyTwoTableEquiv a.1 (order32StateAssignment (rootState a))

private def tableMul (a : Root) (x y : Fin 32) : Fin 32 :=
  label a ((label a).symm x * (label a).symm y)

private def tableMark (a : Root) (x : Fin 32) : ZMod 2 :=
  (rootCharacter a ((label a).symm x)).toAdd

private def hasTrivialMark (a : Root) : Prop := order32StateCharIndex (rootState a) = 0

private instance (a : Root) : Decidable (hasTrivialMark a) :=
  inferInstanceAs (Decidable (_ = (0 : ℕ)))

private def row (a : Root) : OrderThirtyTwoMergeRow :=
  ((orderThirtyTwoMergeRows a.1)[a.2.val]?).getD ⟨0, 0, 0, [], #[]⟩

private def target (a : Root) : Root := orderThirtyTwoMergeRep (row a).target

private def decodeLabel (p : ℕ) (x : Fin 32) : Fin 32 := Fin.ofNat 32 (p >>> (5 * x.val))

private def generator (r : OrderThirtyTwoMergeRow) (j : Fin (r.generators.length + 1)) : Fin 32 :=
  (r.generators[j.val]?).getD 0

private def generatorWord (r : OrderThirtyTwoMergeRow) (x : Fin 32) : List (Fin (r.generators.length + 1)) :=
  let w := (r.words[x.val]?).getD 0
  (List.range (w % 32)).map fun j => Fin.ofNat _ ((w >>> (5 + 3 * j)) % 8)

private def mergeCheck (a : Root) : Prop :=
  if target a = a then True else
  let r := row a
  let b := target a
  let f := decodeLabel r.permutation
  let back := decodeLabel r.inverse
  (hasTrivialMark a ↔ hasTrivialMark b) ∧ f 0 = 0 ∧
    (∀ x : Fin 32, back (f x) = x) ∧
    (∀ x : Fin 32, ((generatorWord r x).map (generator r)).foldr (tableMul a) 0 = x) ∧
    (∀ x : Fin 32, tableMark b (f x) = tableMark a x) ∧
    ∀ (x : Fin 32) (j : Fin (r.generators.length + 1)),
      f (tableMul a x (generator r j)) = tableMul b (f x) (f (generator r j))

private instance (a : Root) : Decidable (mergeCheck a) := by
  unfold mergeCheck
  split <;> infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem valid_merges (i : Fin 14) :
    ∀ j : Fin (order32MarkedRootList i).length, mergeCheck ⟨i, j⟩ := by
  fin_cases i <;> decide +kernel

end Erdos1160
