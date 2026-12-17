module

public import Erdos1160.HigmanSimsBoundedSingleCoefficient
public import Erdos1160.HigmanSimsGlobalChartFromLayers
public import Erdos1160.HigmanSimsInverseFirstDefiningLifts

/-!
# Canonical coefficient rows of the chosen third-layer pivots
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]

/-- Flattening preserves the actual representatives at the chosen labels.
Consequently the bounded chart writes each retained defining third-layer
bracket as its own single generator. -/
theorem exists_simsGlobalStoredChart_of_selectedThirdPivots
    (layers : ∀ j, SimsMarkedOrdinaryLayer G j) (N : ℕ)
    (hN : ∀ j, N ≤ j → (layers j).size = 0)
    {s : ℕ} (core : Fin s → Fin (layers 0).size)
    (b : Fin (layers 1).size → Fin s)
    (sel : SimsOrderedSelection (simsSelectedThirdPositions b).card (layers 2).size)
    (hmark : ∀ j,
      let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
      (layers 2).mark j = simsInverseFirstSuccessorLift ((layers 1).mark p.1)
        ((layers 0).mark (core p.2) : G)) :
    let L := simsFlattenedWeightLayout (k := 1) (L := N) Nat.zero_lt_one (simsMarkedWeightSize layers)
      (simsMarkedWeightSize_zero_outside layers N hN)
    let X := simsGlobalActualChart_of_layers layers N hN
    let m := Fintype.card (SimsFlatWeightSlot 1 N (simsMarkedWeightSize layers))
    ∃ Y : SimsStoredWeightChart G L (List.finRange m),
      Y.actual = X ∧ (∀ a b, Y.power a b < X.rawRadix b) ∧ (∀ a b c, Y.bracket a b c < X.rawRadix c) ∧
      ∀ j : Fin (layers 2).size,
        let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
        Y.bracket (L.locate 2 p.1) (L.locate 1 (core p.2)) =
          fun w => if w = L.locate 3 j then 1 else 0 := by
  let L := simsFlattenedWeightLayout (k := 1) (L := N) Nat.zero_lt_one (simsMarkedWeightSize layers)
    (simsMarkedWeightSize_zero_outside layers N hN)
  let X := simsGlobalActualChart_of_layers layers N hN
  obtain ⟨Y, hY, hpower, hbracket⟩ := exists_simsGlobalStoredChart_of_layers layers N hN
  have hlift (w : ℕ) (q : Fin (simsMarkedWeightSize layers w)) :
      (X.mark (L.locate w q) : G) = (simsMarkedWeightLift layers w q : G) :=
    simsFlattenedWeightMark_locate Nat.zero_lt_one (simsMarkedWeightSize layers)
      (simsMarkedWeightSize_zero_outside layers N hN) (simsMarkedWeightLift layers) w q
  refine ⟨Y, hY, hpower, hbracket, fun j => ?_⟩
  let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
  let a₂ := L.locate 2 p.1
  let a₁ := L.locate 1 (core p.2)
  let a₃ := L.locate 3 j
  have hab : a₂ < a₁ := by
    apply lt_of_not_ge
    intro he
    have hw := L.antitone_weight he
    have hweights : (2 : ℕ) ≤ 1 :=
      (L.locate_weight 2 p.1).symm.le.trans (hw.trans (L.locate_weight 1 (core p.2)).le)
    exact (by decide : ¬ (2 : ℕ) ≤ 1) hweights
  have hrad : 1 < Y.actual.rawRadix a₃ := by
    rw [hY]
    change 1 < X.rawRadix (L.locate 3 j)
    rw [X.rawRadix_locate 3 (by decide) j]
    exact Nat.one_lt_pow ((layers 2).radix_pos j).ne' (by decide : 1 < (2 : ℕ))
  have hm₂ : (Y.actual.mark a₂ : G) = ((layers 1).mark p.1 : G) := by
    rw [hY]
    exact hlift 2 p.1
  have hm₁ : (Y.actual.mark a₁ : G) = ((layers 0).mark (core p.2) : G) := by
    rw [hY]
    exact hlift 1 (core p.2)
  have hm₃ : (Y.actual.mark a₃ : G) = ((layers 2).mark j : G) := by
    rw [hY]
    exact hlift 3 j
  have hreal : inverseFirstCommutator (Y.actual.mark a₂) (Y.actual.mark a₁) = Y.actual.mark a₃ := by
    apply Subtype.ext
    change inverseFirstCommutator ((Y.actual.mark a₂) : G) ((Y.actual.mark a₁) : G) = (Y.actual.mark a₃ : G)
    rw [hm₂, hm₁, hm₃]
    exact (congrArg Subtype.val (hmark j)).symm
  have hb (w : Fin _) : Y.bracket a₂ a₁ w < Y.actual.rawRadix w := by
    rw [hY]
    exact hbracket a₂ a₁ w
  exact Y.bracket_eq_single_of_eq_mark hab hrad hb hreal

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.exists_simsGlobalStoredChart_of_selectedThirdPivots' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsGlobalStoredChart_of_selectedThirdPivots
