module

public import Erdos1160.HigmanSimsPrescribedThirdChart
public import Erdos1160.HigmanSimsSelectedThirdPivotRows

/-!
# A global chart using inverse-first defining lifts from the third layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- A generic successor may use the exact inverse-first commutators of its
selected pairs and retain the same local relative radices. -/
theorem nonempty_simsMarkedOrdinaryLayerStepWith_inverseFirst {n b : ℕ}
    (hG : IsPGroup 2 G) (L : SimsMarkedOrdinaryLayer G n) (x : Fin b → G)
    (hx : closure (Set.range x) = ⊤) :
    Nonempty (SimsMarkedOrdinaryLayerStepWith L x (simsInverseFirstSuccessorLift (n := n))) := by
  obtain ⟨step⟩ := nonempty_simsMarkedOrdinaryLayerStep hG L x hx
  let v (j : Fin step.next.size) : simsOrdinaryCentralTerm G (n + 1) :=
    let p := simsOrderedPairLabel step.selected j
    simsInverseFirstSuccessorLift (L.mark p.1) (x p.2)
  have hv (j : Fin step.next.size) :
      simsOrdinaryLayerProject G (n + 1) (v j) =
        simsOrdinaryLayerProject G (n + 1) (step.next.mark j) := by
    rw [step.mark_eq]
    exact simsOrdinaryLayerProject_inverseFirstSuccessorLift _ _
  exact ⟨⟨step.next.replaceRepresentatives v hv, step.selected, fun _ => rfl⟩⟩

/-- Choose the prescribed third pivots in the stored convention, continue
with exact inverse-first successors in the core, then make the unit-vector
rows in the bounded ambient chart explicit. -/
theorem exists_simsGlobalStoredChart_of_prescribedInverseFirstThird [Group.IsNilpotent G]
    (hG : IsPGroup 2 G) (C : Subgroup G)
    (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
    {s : ℕ} (x : Fin s → C) (hx : closure (Set.range x) = ⊤)
    (first : SimsMarkedOrdinaryLayer G 0) (second : SimsMarkedOrdinaryLayer G 1)
    (third : SimsMarkedOrdinaryLayer G 2) (core : Fin s → Fin first.size)
    (hxfirst : ∀ k, (x k : G) = (first.mark (core k) : G))
    (b : Fin second.size → Fin s)
    (sel : SimsOrderedSelection (simsSelectedThirdPositions b).card third.size)
    (hthird : ∀ j,
      let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
      third.mark j = simsInverseFirstSuccessorLift (second.mark p.1) (x p.2 : G)) :
    let lift := fun n => simsInverseFirstSuccessorLift (G := C) (n := n)
    let advance := fun n (L : SimsMarkedOrdinaryLayer C (n + 2)) =>
      nonempty_simsMarkedOrdinaryLayerStepWith_inverseFirst (hG.to_subgroup C) L x hx
    let layers := simsCoreGlobalLayersFromThird C h₂ x lift advance first second third
    let N := Group.nilpotencyClass G
    ∃ hN : ∀ j, N ≤ j → (layers j).size = 0,
      let L := simsFlattenedWeightLayout (k := 1) (L := N) Nat.zero_lt_one (simsMarkedWeightSize layers)
        (simsMarkedWeightSize_zero_outside layers N hN)
      let X := simsGlobalActualChart_of_layers layers N hN
      let m := Fintype.card (SimsFlatWeightSlot 1 N (simsMarkedWeightSize layers))
      ∃ Y : SimsStoredWeightChart G L (List.finRange m),
        Y.actual = X ∧ (∀ a b, Y.power a b < X.rawRadix b) ∧ (∀ a b c, Y.bracket a b c < X.rawRadix c) ∧
        ∀ j : Fin third.size,
          let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
          Y.bracket (L.locate 2 p.1) (L.locate 1 (core p.2)) = fun w => if w = L.locate 3 j then 1 else 0 := by
  let lift := fun n => simsInverseFirstSuccessorLift (G := C) (n := n)
  let advance := fun n (L : SimsMarkedOrdinaryLayer C (n + 2)) =>
    nonempty_simsMarkedOrdinaryLayerStepWith_inverseFirst (hG.to_subgroup C) L x hx
  let layers := simsCoreGlobalLayersFromThird C h₂ x lift advance first second third
  have hN (j : ℕ) (hj : Group.nilpotencyClass G ≤ j) : (layers j).size = 0 :=
    (layers j).size_eq_zero_of_term_eq_bot (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hj)
  have hmark (j : Fin (layers 2).size) :
      let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
      (layers 2).mark j = simsInverseFirstSuccessorLift ((layers 1).mark p.1)
        ((layers 0).mark (core p.2) : G) := by
    let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
    change third.mark j =
      simsInverseFirstSuccessorLift (second.mark p.1) (first.mark (core p.2) : G)
    rw [← hxfirst]
    exact hthird j
  exact ⟨hN, exists_simsGlobalStoredChart_of_selectedThirdPivots layers _ hN core b sel hmark⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.exists_simsGlobalStoredChart_of_prescribedInverseFirstThird' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsGlobalStoredChart_of_prescribedInverseFirstThird
