module

public import Erdos1160.HigmanCoefficientMap
public import Erdos1160.HigmanCount
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The exact number of spanning Higman coefficient families

The coefficient columns span the target precisely when the transpose
rows are linearly independent. The independent rows can then be counted
one at a time.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

private theorem spans_iff_independent_rows {d k : ℕ} (b : Idx d → Fin k → ZMod 2) :
    Spans b ↔ LinearIndependent (ZMod 2) (fun j i => b i j) := by
  classical
  let A : Matrix (Fin k) (Idx d) (ZMod 2) := fun j i => b i j
  have hmap : A.mulVec = coefficientLinearMap b := by
    ext u j
    simp [A, Matrix.mulVec, dotProduct, coefficientLinearMap, Fintype.linearCombination_apply, mul_comm]
  rw [← coefficientLinearMap_surjective_iff b, ← hmap, Matrix.mulVec_surjective_iff_rank_eq_card,
    Matrix.rank_eq_finrank_span_row]
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range A.row)) = Fintype.card (Fin k) ↔
    LinearIndependent (ZMod 2) A.row
  rw [linearIndependent_iff_card_eq_finrank_span]
  simp only [Set.finrank, eq_comm]

private def spanningEquivIndependentRows (d k : ℕ) :
    {b : Idx d → Fin k → ZMod 2 // Spans b} ≃
      {s : Fin k → Idx d → ZMod 2 // LinearIndependent (ZMod 2) s} where
  toFun b := ⟨fun j i => b.val i j, (spans_iff_independent_rows b.val).mp b.property⟩
  invFun s := ⟨fun i j => s.val j i, (spans_iff_independent_rows _).mpr s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- If there are at least `k` coefficient positions, then the number
of spanning families is exactly the ordered independent row product. -/
theorem card_spanning_eq_prod (d k : ℕ) (hk : k ≤ d * (d + 1) / 2) :
    #(spanning d k) = ∏ i : Fin k, (2 ^ (d * (d + 1) / 2) - 2 ^ i.val) := by
  classical
  have hdim : Module.finrank (ZMod 2) (Idx d → ZMod 2) = d * (d + 1) / 2 := by
    rw [Module.finrank_fintype_fun_eq_card, card_idx]
  let e : ↥(spanning d k) ≃ {b : Idx d → Fin k → ZMod 2 // Spans b} :=
    Equiv.subtypeEquivRight fun b => by simp [spanning]
  rw [← Fintype.card_coe (spanning d k), ← Nat.card_eq_fintype_card, Nat.card_congr e,
    Nat.card_congr (spanningEquivIndependentRows d k)]
  have hcard := card_linearIndependent (K := ZMod 2) (V := Idx d → ZMod 2) (hdim.symm ▸ hk)
  simpa only [hdim, ZMod.card] using hcard

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_spanning_eq_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_spanning_eq_prod
