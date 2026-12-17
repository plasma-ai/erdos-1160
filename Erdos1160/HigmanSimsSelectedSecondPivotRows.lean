module

public import Erdos1160.HigmanSimsSelectedThirdPivotRows

/-!
# Exact defining rows for the second layer of a Sims chart
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]

/-- The actual inverse-first defining pairs of the second layer have their
unit rows in any bounded chart on the flattened actual marks. -/
theorem SimsStoredWeightChart.secondPivotRows_of_layers
    (layers : ∀ j, SimsMarkedOrdinaryLayer G j) (N : ℕ)
    (hN : ∀ j, N ≤ j → (layers j).size = 0)
    (a b : Fin (layers 1).size → Fin (layers 0).size) (hab : ∀ j, a j < b j)
    (hmark : ∀ j, ((layers 1).mark j : G) =
      inverseFirstCommutator ((layers 0).mark (a j) : G) ((layers 0).mark (b j) : G)) :
    let L := simsFlattenedWeightLayout (k := 1) (L := N) Nat.zero_lt_one (simsMarkedWeightSize layers)
      (simsMarkedWeightSize_zero_outside layers N hN)
    let X := simsGlobalActualChart_of_layers layers N hN
    let m := Fintype.card (SimsFlatWeightSlot 1 N (simsMarkedWeightSize layers))
    ∀ Y : SimsStoredWeightChart G L (List.finRange m),
      Y.actual = X → (∀ a b c, Y.bracket a b c < X.rawRadix c) →
      ∀ j, Y.bracket (L.locate 1 (a j)) (L.locate 1 (b j)) =
        fun w => if w = L.locate 2 j then 1 else 0 := by
  intro L X m Y hY hbracket j
  let u := L.locate 1 (a j)
  let v := L.locate 1 (b j)
  let w := L.locate 2 j
  have hlift (i : ℕ) (p : Fin (simsMarkedWeightSize layers i)) :
      (X.mark (L.locate i p) : G) = (simsMarkedWeightLift layers i p : G) :=
    simsFlattenedWeightMark_locate Nat.zero_lt_one (simsMarkedWeightSize layers)
      (simsMarkedWeightSize_zero_outside layers N hN) (simsMarkedWeightLift layers) i p
  have huv : u < v := (L.locate 1).strictMono (hab j)
  have hrad : 1 < Y.actual.rawRadix w := by
    rw [hY]
    change 1 < X.rawRadix (L.locate 2 j)
    rw [X.rawRadix_locate 2 (by decide) j]
    exact Nat.one_lt_pow ((layers 1).radix_pos j).ne' (by decide : 1 < (2 : ℕ))
  have hu : (Y.actual.mark u : G) = ((layers 0).mark (a j) : G) := by
    rw [hY]
    exact hlift 1 (a j)
  have hv : (Y.actual.mark v : G) = ((layers 0).mark (b j) : G) := by
    rw [hY]
    exact hlift 1 (b j)
  have hw : (Y.actual.mark w : G) = ((layers 1).mark j : G) := by
    rw [hY]
    exact hlift 2 j
  have hreal : inverseFirstCommutator (Y.actual.mark u) (Y.actual.mark v) = Y.actual.mark w := by
    apply Subtype.ext
    change inverseFirstCommutator ((Y.actual.mark u) : G) ((Y.actual.mark v) : G) = (Y.actual.mark w : G)
    rw [hu, hv, hw]
    exact (hmark j).symm
  have hb (p : Fin m) : Y.bracket u v p < Y.actual.rawRadix p := by
    rw [hY]
    exact hbracket u v p
  exact Y.bracket_eq_single_of_eq_mark huv hrad hb hreal

/-- The same bounded global chart has both sets of exact defining rows.
The second-layer defining rows occupy distinct first-layer pair positions. -/
theorem exists_simsGlobalStoredChart_of_selectedSecondAndThirdPivots
    (layers : ∀ j, SimsMarkedOrdinaryLayer G j) (N : ℕ)
    (hN : ∀ j, N ≤ j → (layers j).size = 0)
    {s : ℕ} (core : Fin s ↪o Fin (layers 0).size)
    (a b : Fin (layers 1).size → Fin s) (hab : ∀ j, a j < b j)
    (hsecond : ∀ j, ((layers 1).mark j : G) =
      inverseFirstCommutator ((layers 0).mark (core (a j)) : G) ((layers 0).mark (core (b j)) : G))
    (sel : SimsOrderedSelection (simsSelectedThirdPositions b).card (layers 2).size)
    (hthird : ∀ j,
      let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
      (layers 2).mark j = simsInverseFirstSuccessorLift ((layers 1).mark p.1)
        ((layers 0).mark (core p.2) : G)) :
    let L := simsFlattenedWeightLayout (k := 1) (L := N) Nat.zero_lt_one (simsMarkedWeightSize layers)
      (simsMarkedWeightSize_zero_outside layers N hN)
    let X := simsGlobalActualChart_of_layers layers N hN
    let m := Fintype.card (SimsFlatWeightSlot 1 N (simsMarkedWeightSize layers))
    ∃ Y : SimsStoredWeightChart G L (List.finRange m),
      Y.actual = X ∧ (∀ a b, Y.power a b < X.rawRadix b) ∧ (∀ a b c, Y.bracket a b c < X.rawRadix c) ∧
      (∀ j : Fin (layers 1).size,
        Y.bracket (L.locate 1 (core (a j))) (L.locate 1 (core (b j))) =
          fun w => if w = L.locate 2 j then 1 else 0) ∧
      (∀ j : Fin (layers 2).size,
        let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
        Y.bracket (L.locate 2 p.1) (L.locate 1 (core p.2)) =
          fun w => if w = L.locate 3 j then 1 else 0) ∧
      Function.Injective (fun j => (core (a j), core (b j))) := by
  let L := simsFlattenedWeightLayout (k := 1) (L := N) Nat.zero_lt_one (simsMarkedWeightSize layers)
    (simsMarkedWeightSize_zero_outside layers N hN)
  obtain ⟨Y, hY, hpower, hbracket, hthirdRows⟩ :=
    exists_simsGlobalStoredChart_of_selectedThirdPivots layers N hN core b sel hthird
  have hsecondRows := SimsStoredWeightChart.secondPivotRows_of_layers layers N hN
    (core ∘ a) (core ∘ b) (fun j => core.strictMono (hab j)) hsecond Y hY hbracket
  refine ⟨Y, hY, hpower, hbracket, hsecondRows, hthirdRows, ?_⟩
  intro j k he
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  have hrow :
      (fun w => if w = L.locate 2 j then 1 else 0) =
        (fun w => if w = L.locate 2 k then 1 else 0) := calc
    _ = Y.bracket (L.locate 1 (core (a j))) (L.locate 1 (core (b j))) := (hsecondRows j).symm
    _ = Y.bracket (L.locate 1 (core (a k))) (L.locate 1 (core (b k))) :=
      congrArg₂ Y.bracket (congrArg (L.locate 1) ha) (congrArg (L.locate 1) hb)
    _ = _ := hsecondRows k
  apply (L.locate 2).injective
  by_contra hne
  have h := congrFun hrow (L.locate 2 j)
  exact Nat.one_ne_zero ((ite_eq_left rfl).symm.trans (h.trans (ite_eq_right hne)))

end Erdos1160.Higman
