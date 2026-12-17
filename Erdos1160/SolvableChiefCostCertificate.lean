module

public import Erdos1160.SolvableResidualCoverBase
import all Erdos1160.CumulativeThirteenStructuralResidual
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

public section

open Finset

namespace Erdos1160.SeedThirteen

def ChiefCostBound (n z : ℕ) : Prop :=
  ∀ fuel, solvableChiefCountTable refinedChiefActionCount fuel n ≤ z

@[expose] def chiefDivisorSet (n : ℕ) : Finset ℕ :=
  n.primeFactors.biUnion fun p => (Icc 1 (padicValNat p n)).image fun r => p ^ r

@[expose] def chiefWeight (n d : ℕ) : ℕ :=
  let q := n / d
  let a := if d = 2 then 1 else if d = 3 then 2 ^ padicValNat 2 q else q
  a * d ^ (padicValNat d.minFac q + 1).choose 2

theorem chiefCostBound_one : ChiefCostBound 1 1 := by
  intro fuel
  cases fuel <;> simp [solvableChiefCountTable]

theorem chiefCostBound_step {n z : ℕ} {ds : Finset ℕ} (cap : ℕ → ℕ)
    (hn : n ≠ 1) (hz : 1 ≤ z) (hd : chiefDivisorSet n = ds)
    (hc : ∀ d ∈ ds, ChiefCostBound (n / d) (cap d))
    (hs : (∑ d ∈ ds, cap d * chiefWeight n d) ≤ z) : ChiefCostBound n z := by
  intro fuel
  cases fuel with
  | zero => exact hz
  | succ f =>
    rw [solvableChiefCountTable, ite_eq_right hn]
    change (∑ d ∈ chiefDivisorSet n,
      solvableChiefCountTable refinedChiefActionCount f (n / d) * chiefWeight n d) ≤ z
    rw [hd]
    exact (sum_le_sum fun d h => Nat.mul_le_mul_right _ (hc d h f)).trans hs

@[expose] def chiefEdgeDivisors (es : List (ℕ × ℕ)) : Finset ℕ := (es.map Prod.fst).toFinset

@[expose] def chiefEdgeCap (es : List (ℕ × ℕ)) (d : ℕ) : ℕ := (es.lookup d).getD 0

@[expose] def ChiefEdgesBound (n : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (d, c) :: es => ChiefCostBound (n / d) c ∧ ChiefEdgesBound n es

theorem chiefCostBound_edges {n z : ℕ} (es : List (ℕ × ℕ)) (hn : n ≠ 1) (hz : 1 ≤ z)
    (hd : chiefDivisorSet n = chiefEdgeDivisors es) (hc : ChiefEdgesBound n es)
    (hs : (∑ d ∈ chiefEdgeDivisors es, chiefEdgeCap es d * chiefWeight n d) ≤ z) :
    ChiefCostBound n z := by
  refine chiefCostBound_step _ hn hz hd ?_ hs
  clear hn hz hd hs
  intro d h
  induction es with
  | nil => simp [chiefEdgeDivisors] at h
  | cons e es ih =>
    obtain ⟨a, c⟩ := e
    have he : ChiefCostBound (n / a) c ∧ ChiefEdgesBound n es := hc
    have hm : d = a ∨ d ∈ chiefEdgeDivisors es := by simpa [chiefEdgeDivisors] using h
    by_cases ha : d = a
    · subst d
      simpa [chiefEdgeCap] using he.1
    · have ht : ChiefCostBound (n / d) (chiefEdgeCap es d) := by
        apply ih <;> first | exact hm.resolve_left ha | exact he.2
      simpa [chiefEdgeCap, List.lookup_cons, beq_eq_false_iff_ne.mpr ha] using ht

@[expose] def chiefDivisorsOfFactors (n : ℕ) (fs : List ℕ) : Finset ℕ :=
  fs.toFinset.biUnion fun p => (Icc 1 (padicValNat p n)).image fun r => p ^ r

theorem chiefDivisorSet_of_factors {n : ℕ} (fs : List ℕ) {ds : Finset ℕ}
    (hn : fs.prod = n) (hp : fs.all (fun p => decide p.Prime) = true)
    (hd : chiefDivisorsOfFactors n fs = ds) : chiefDivisorSet n = ds := by
  have hm := Nat.primeFactorsList_unique hn (fun p h => of_decide_eq_true (List.all_eq_true.mp hp p h))
  have he : n.primeFactors = fs.toFinset := by
    ext p
    simpa only [Nat.primeFactors, List.mem_toFinset] using (hm.mem_iff (a := p)).symm
  simpa only [chiefDivisorSet, he, chiefDivisorsOfFactors] using hd

theorem solvableCost_le_of_chiefCostBound {n z : ℕ} (h : ChiefCostBound n z) :
    solvableCost n ≤ z := h 13

end Erdos1160.SeedThirteen
