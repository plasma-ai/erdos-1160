module

public import Erdos1160.HigmanSimsCoreLayerRecursion
public import Erdos1160.HigmanSimsFlattenedWeightChart
public import Erdos1160.HigmanSimsGlobalChartCollection

meta import Lean.Elab.Tactic.Omega

/-!
# Global chart from the actual sorted ordinary layers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G : Type*} [Group G]

/-- Convert the ordinary series index into the positive weight. -/
def simsMarkedWeightSize (layers : ∀ j, SimsMarkedOrdinaryLayer G j) : ℕ → ℕ
  | 0 => 0
  | j + 1 => (layers j).size

/-- Use the same actual lift when viewing an ordinary layer as a weight. -/
def simsMarkedWeightLift (layers : ∀ j, SimsMarkedOrdinaryLayer G j) :
    ∀ j, Fin (simsMarkedWeightSize layers j) → simsWeightSubgroup G j
  | 0 => Fin.elim0
  | j + 1 => (layers j).mark

/-- Preserve the ordered exact radices under the change of indexing. -/
def simsMarkedWeightExponent (layers : ∀ j, SimsMarkedOrdinaryLayer G j) :
    ∀ j, Fin (simsMarkedWeightSize layers j) → ℕ
  | 0 => Fin.elim0
  | j + 1 => (layers j).radixExponent

private theorem simsMarkedWeight_project_succ (layers : ∀ j, SimsMarkedOrdinaryLayer G j) (j : ℕ) :
    simsWeightStripMap G (j + 1) (j + 2) ∘ simsMarkedWeightLift layers (j + 1) =
      (simsWeightFactorEquivStrip G (j + 1)).toMonoidHom ∘ (simsOrdinaryLayerProject G j ∘ (layers j).mark) := by
  funext p
  exact (simsWeightFactorEquivStrip_apply_mk G (j + 1) ((layers j).mark p)).symm

theorem simsMarkedWeight_generates (layers : ∀ j, SimsMarkedOrdinaryLayer G j) (j : ℕ)
    (hj : 1 ≤ j) :
    closure (Set.range (simsWeightStripMap G j (j + 1) ∘ simsMarkedWeightLift layers j)) = ⊤ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  let e := simsWeightFactorEquivStrip G (j + 1)
  have h := congrArg (Subgroup.map e.toMonoidHom) (layers j).generates
  rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top_of_surjective e.toMonoidHom e.surjective] at h
  exact (congrArg (fun f => closure (Set.range f)) (simsMarkedWeight_project_succ layers j)).trans h

theorem simsMarkedWeight_relIndex (layers : ∀ j, SimsMarkedOrdinaryLayer G j) (j : ℕ)
    (hj : 1 ≤ j) (p : Fin (simsMarkedWeightSize layers j)) :
    (generatorPrefix (simsWeightStripMap G j (j + 1) ∘ simsMarkedWeightLift layers j) p.val).relIndex
      (generatorPrefix (simsWeightStripMap G j (j + 1) ∘ simsMarkedWeightLift layers j) (p.val + 1)) =
        2 ^ simsMarkedWeightExponent layers j p := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  rw [simsMarkedWeight_project_succ]
  exact (simsGeneratorPrefix_relIndex_equiv (simsWeightFactorEquivStrip G (j + 1))
    (simsOrdinaryLayerProject G j ∘ (layers j).mark) p).trans ((layers j).relIndex p)

/-- Nilpotence allows the positive-weight table to be restricted to one
finite interval. -/
theorem simsMarkedWeightSize_zero_outside (layers : ∀ j, SimsMarkedOrdinaryLayer G j)
    (N : ℕ) (hN : ∀ j, N ≤ j → (layers j).size = 0) :
    ∀ j, ¬ (1 ≤ j ∧ j < 1 + N) → simsMarkedWeightSize layers j = 0 := by
  intro j hj
  cases j with
  | zero => rfl
  | succ j => exact hN j (by omega)

/-- Flatten the actual sorted marks and preserve the projected indices in
every layer. The window has `N` positive weights. -/
noncomputable def simsGlobalActualChart_of_layers (layers : ∀ j, SimsMarkedOrdinaryLayer G j)
    (N : ℕ) (hN : ∀ j, N ≤ j → (layers j).size = 0) :
    SimsActualWeightChart G
      (simsFlattenedWeightLayout (k := 1) (L := N) Nat.zero_lt_one (simsMarkedWeightSize layers)
        (simsMarkedWeightSize_zero_outside layers N hN)) :=
  simsFlattenedWeightChart Nat.zero_lt_one (simsMarkedWeightSize layers)
    (simsMarkedWeightSize_zero_outside layers N hN) (simsMarkedWeightLift layers)
    (simsMarkedWeightExponent layers) (simsMarkedWeight_generates layers) (simsMarkedWeight_relIndex layers)

/-- The chosen local lifts give a global bounded stored chart with the same
actual layer marks and exact relative indices. -/
theorem exists_simsGlobalStoredChart_of_layers [Finite G] [Group.IsNilpotent G]
    (layers : ∀ j, SimsMarkedOrdinaryLayer G j) (N : ℕ)
    (hN : ∀ j, N ≤ j → (layers j).size = 0) :
    let L := simsFlattenedWeightLayout (k := 1) (L := N) Nat.zero_lt_one (simsMarkedWeightSize layers)
      (simsMarkedWeightSize_zero_outside layers N hN)
    let X := simsGlobalActualChart_of_layers layers N hN
    let m := Fintype.card (SimsFlatWeightSlot 1 N (simsMarkedWeightSize layers))
    ∃ Y : SimsStoredWeightChart G L (List.finRange m),
      Y.actual = X ∧ (∀ a b, Y.power a b < X.rawRadix b) ∧
      ∀ a b c, Y.bracket a b c < X.rawRadix c :=
  (simsGlobalActualChart_of_layers layers N hN).exists_stored_chart

/-- Keep the prescribed first two markings and the recursively selected
labels of the fixed core in a single global stored chart. -/
theorem exists_simsGlobalStoredChart_of_prescribedCore [Finite G] [Group.IsNilpotent G]
    (hG : IsPGroup 2 G) (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    {b : ℕ} (x : Fin b → C) (hx : closure (Set.range x) = ⊤)
    (first : SimsMarkedOrdinaryLayer G 0) (second : SimsMarkedOrdinaryLayer G 1) :
    let layers := simsCoreSortedGlobalLayers hG C h₂ x hx first second
    ∃ (N : ℕ) (hN : ∀ j, N ≤ j → (layers j).size = 0),
      let L := simsFlattenedWeightLayout (k := 1) (L := N) Nat.zero_lt_one (simsMarkedWeightSize layers)
        (simsMarkedWeightSize_zero_outside layers N hN)
      let X := simsGlobalActualChart_of_layers layers N hN
      let m := Fintype.card (SimsFlatWeightSlot 1 N (simsMarkedWeightSize layers))
      ∃ Y : SimsStoredWeightChart G L (List.finRange m),
        Y.actual = X ∧ (∀ a b, Y.power a b < X.rawRadix b) ∧
        ∀ a b c, Y.bracket a b c < X.rawRadix c := by
  obtain ⟨N, hN⟩ := simsCoreSortedGlobalLayers_eventually_empty hG C h₂ x hx first second
  exact ⟨N, hN, exists_simsGlobalStoredChart_of_layers _ N hN⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.exists_simsGlobalStoredChart_of_prescribedCore' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsGlobalStoredChart_of_prescribedCore
