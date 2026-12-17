module

public import Erdos1160.HigmanSimsActualShiftedDefect

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {G H : Type*} [Group G] [Group H] {ξ n : ℕ}
variable {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}
variable {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord}

private def simsDefectReindex {a c d : ℕ} (h : c = d)
    (e : simsWeightStrip G a c ≃* simsWeightStrip H a c) :
    simsWeightStrip G a d ≃* simsWeightStrip H a d := h ▸ e

private theorem simsDefectReindex_graph {a c d : ℕ} (h : c = d)
    (e : simsWeightStrip G a c ≃* simsWeightStrip H a c) :
    simsWeightMatchedAtCut (simsDefectReindex h e) = simsWeightMatchedAtCut e := by
  subst d
  rfl

private theorem simsDefectReindex_marks {a c d : ℕ} (ha : 0 < a) (h : c = d)
    (e : simsWeightStrip G a c ≃* simsWeightStrip H a c) (he : SimsOneExcessPreserves ha e X Y) :
    SimsOneExcessPreserves ha (simsDefectReindex h e) X Y := by
  subst d
  exact he

/-- A full prior prefix gives a system with low and high comparisons on the actual chart marks. -/
theorem exists_simsDefectSystem_of_prefix [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    (P : ∀ C, SimsStoredChartPrefix X Y C ξ) :
    ∃ S : SimsDefectSystem G H ξ, ∀ i hi,
      SimsOneExcessPreserves hi (S.cut i hi).low X Y ∧ SimsOneExcessPreserves hi (S.cut i hi).high X Y := by
  obtain ⟨e, E, he, hE, htr, _, hanti, hbr⟩ := exists_simsUniformDefectComparisons P
  let F (i : ℕ) := if hi : 0 < i then simsWeightMatchedPairs (e i hi) else ⊤
  have hF (i : ℕ) (hi : 0 < i) : F i = simsWeightMatchedPairs (e i hi) := by simp [F, hi]
  let T (i : ℕ) (hi : 0 < i) : SimsSplitReadCut (F i) i ξ := ⟨e i hi, E i hi, (hF i hi).le, htr i hi⟩
  let N (i : ℕ) (_hi : 0 < i) := simsDefectReindex (show i + 1 + ξ = i + ξ + 1 by omega)
    (e (i + 1) (Nat.succ_pos i))
  have hN (i : ℕ) (hi : 0 < i) : F (i + 1) = simsWeightMatchedAtCut (N i hi) :=
    (hF (i + 1) (Nat.succ_pos i)).trans (simsDefectReindex_graph _ _).symm
  let S : SimsDefectSystem G H ξ :=
    { F := F
      anti := hanti
      bracket := hbr
      cut := T
      low_eq := hF
      high_le := fun i hi => (simsMatched_le_of_diagram le_rfl (Nat.le_succ (i + ξ)) (e i hi) (E i hi)
        (htr i hi)).trans (hF i hi).ge
      next := N
      next_eq := hN
      square := fun i hi => (SimsWeightChartTailLayout.ofCut layout i).comparison_commutes
        (SimsWeightChartTailLayout.ofCut layout (i + 1)) hi (Nat.le_succ i) le_rfl X.actual Y.actual
        (E i hi) (N i hi) (hE i hi)
        (simsDefectReindex_marks (Nat.succ_pos i) _ _ (he (i + 1) (Nat.succ_pos i))) }
  exact ⟨S, fun i hi => ⟨he i hi, hE i hi⟩⟩

/-- Above the highest stored mark, every radix block has empty index type. -/
theorem SimsStoredChartPrefix.allCuts_of_weight_lt {C : ℕ} (P : SimsStoredChartPrefix X Y C ξ)
    (hC : ∀ a, layout.weight a < C) (d : ℕ) : SimsStoredChartPrefix X Y d ξ := by
  refine ⟨?_, P.power, P.bracket⟩
  intro j hj _
  by_cases h : j < C
  · exact P.layer_blocks j hj h
  · have he : X.actual.radixExponent j = Y.actual.radixExponent j := by
      funext p
      have hp := hC (layout.locate j p)
      rw [layout.locate_weight j p] at hp
      exact (h hp).elim
    exact congrArg List.ofFn he

/-- One finite-cut prefix above all actual marked weights supplies the whole system. -/
theorem exists_simsDefectSystem_of_bounded_prefix [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    {C : ℕ} (P : SimsStoredChartPrefix X Y C ξ) (hC : ∀ a, layout.weight a < C) :
    ∃ S : SimsDefectSystem G H ξ, ∀ i hi,
      SimsOneExcessPreserves hi (S.cut i hi).low X Y ∧ SimsOneExcessPreserves hi (S.cut i hi).high X Y :=
  exists_simsDefectSystem_of_prefix (P.allCuts_of_weight_lt hC)

/-- The maximum marked weight gives a canonical finite cutoff, also for an empty layout. -/
theorem exists_simsDefectSystem_of_marked_prefix [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    (P : SimsStoredChartPrefix X Y (Finset.univ.sup layout.weight + 1) ξ) :
    ∃ S : SimsDefectSystem G H ξ, ∀ i hi,
      SimsOneExcessPreserves hi (S.cut i hi).low X Y ∧ SimsOneExcessPreserves hi (S.cut i hi).high X Y :=
  exists_simsDefectSystem_of_bounded_prefix P fun a =>
    Nat.lt_succ_of_le (Finset.le_sup (f := layout.weight) (Finset.mem_univ a))

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.exists_simsDefectSystem_of_marked_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsDefectSystem_of_marked_prefix
