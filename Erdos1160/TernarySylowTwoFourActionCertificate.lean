module

public import Erdos1160.TernarySylowTwoWords
import all Erdos1160.TernarySylowTwoWords
import all Erdos1160.TernarySylowTwoMatrices

/-!
# Rank-two ternary covers for order-four actions

List the rotation-coset charts of the subgroups of the sixteen-element
matrix group. The representative tables are checked on these charts by
conjugation and by changing the generators of the acting group.
-/

@[expose] public section

namespace Erdos1160

private def subgroupSeeds : Fin 15 → Fin 8 × Code :=
  ![(1, (0, false)),
    (1, (0, true)),
    (2, (0, false)),
    (2, (0, true)),
    (2, (1, true)),
    (4, (0, false)),
    (4, (0, true)),
    (4, (1, true)),
    (4, (2, true)),
    (4, (3, true)),
    (0, (0, false)),
    (0, (0, true)),
    (0, (2, true)),
    (0, (4, true)),
    (0, (6, true))]

private def subgroupCodes (d : Fin 15) : Finset Code :=
  ternaryWordCodes (subgroupSeeds d).1 (subgroupSeeds d).2

private def cyclicCodeReps (d : Fin 15) : Finset Code :=
  ((![[(0, false), (2, false), (4, false)],
    [(0, false), (0, true), (1, true), (2, false), (4, false)],
    [(0, false), (2, false), (4, false)],
    [(0, false), (0, true), (2, false), (2, true), (4, false)],
    [(0, false), (1, true), (2, false), (3, true), (4, false)],
    [(0, false), (4, false)],
    [(0, false), (0, true), (4, false), (4, true)],
    [(0, false), (1, true), (4, false)],
    [(0, false), (2, true), (4, false), (6, true)],
    [(0, false), (3, true), (4, false)],
    [(0, false)],
    [(0, false), (0, true)],
    [(0, false), (2, true)],
    [(0, false), (4, true)],
    [(0, false), (6, true)]] : Fin 15 → List Code) d).toFinset

private def kleinCodeReps (d : Fin 15) : Finset (Code × Code) :=
  ((![[((0, false), (0, false)), ((0, false), (4, false))],
    [((0, false), (0, false)), ((0, false), (0, true)), ((0, false), (4, false)), ((0, true), (4, false))],
    [((0, false), (0, false)), ((0, false), (4, false))],
    [((0, false), (0, false)), ((0, false), (0, true)), ((0, false), (2, true)),
      ((0, false), (4, false)), ((0, true), (4, false)), ((2, true), (4, false))],
    [((0, false), (0, false)), ((0, false), (4, false))],
    [((0, false), (0, false)), ((0, false), (4, false))],
    [((0, false), (0, false)), ((0, false), (0, true)), ((0, false), (4, false)),
      ((0, false), (4, true)), ((0, true), (4, false))],
    [((0, false), (0, false)), ((0, false), (4, false))],
    [((0, false), (0, false)), ((0, false), (2, true)), ((0, false), (4, false)),
      ((0, false), (6, true)), ((2, true), (4, false))],
    [((0, false), (0, false)), ((0, false), (4, false))],
    [((0, false), (0, false))],
    [((0, false), (0, false)), ((0, false), (0, true))],
    [((0, false), (0, false)), ((0, false), (2, true))],
    [((0, false), (0, false)), ((0, false), (4, true))],
    [((0, false), (0, false)), ((0, false), (6, true))]] : Fin 15 → List (Code × Code)) d).toFinset

private def conjugateCode (u a : Code) : Code :=
  codeMul (codeMul u a) (codeInv u)

private def kleinCodeEntry (a b : Code) : Fin 3 → Code := ![a, b, codeMul a b]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem subgroupCode_chart :
    ∀ (r : Fin 8) (b : Code), (b.2 = true ∨ b = ternaryCodeOne) →
      codeMul b b ∈ ternaryCycleCodes r → ∃ d : Fin 15, ternaryWordCodes r b = subgroupCodes d := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cyclicCodeReps_data (d : Fin 15) :
    (cyclicCodeReps d).card ≤ 5 ∧ cyclicCodeReps d ⊆ subgroupCodes d := by
  fin_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem kleinCodeReps_data (d : Fin 15) :
    (kleinCodeReps d).card ≤ 6 ∧
      ∀ v : kleinCodeReps d, v.val.1 ∈ subgroupCodes d ∧ v.val.2 ∈ subgroupCodes d := by
  fin_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cyclicCodeReps_cover (d : Fin 15) :
    ∀ a : subgroupCodes d, ternaryCodePow a.val 4 = ternaryCodeOne →
      ∃ b : cyclicCodeReps d, ∃ u : subgroupCodes d,
        conjugateCode u.val a.val = b.val ∨ conjugateCode u.val (codeInv a.val) = b.val := by
  fin_cases d <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem kleinCodeReps_cover (d : Fin 15) :
    ∀ a b : subgroupCodes d,
      ternaryCodePow a.val 2 = ternaryCodeOne → ternaryCodePow b.val 2 = ternaryCodeOne →
      codeMul a.val b.val = codeMul b.val a.val →
      ∃ v : kleinCodeReps d, ∃ u : subgroupCodes d, ∃ i j : Fin 3, i ≠ j ∧
        (conjugateCode u.val (kleinCodeEntry a.val b.val i),
          conjugateCode u.val (kleinCodeEntry a.val b.val j)) = v.val := by
  fin_cases d <;> decide +kernel

end Erdos1160
