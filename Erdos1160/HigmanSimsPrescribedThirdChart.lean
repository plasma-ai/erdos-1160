module

public import Erdos1160.HigmanSimsGlobalChartFromLayers

/-!
# Continue the layer marking from a prescribed third layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup

variable {G : Type*} [Group G]

/-- A successor records the selected pair and its actual lift. The lift
function specifies the commutator convention used by the stored rows. -/
structure SimsMarkedOrdinaryLayerStepWith {n b : ℕ}
    (L : SimsMarkedOrdinaryLayer G n) (x : Fin b → G)
    (lift : simsOrdinaryCentralTerm G n → G → simsOrdinaryCentralTerm G (n + 1)) where
  next : SimsMarkedOrdinaryLayer G (n + 1)
  selected : SimsOrderedPairSelection L.size b next.size
  mark_eq : ∀ i,
    next.mark i = lift (L.mark (simsOrderedPairLabel selected i).1) (x (simsOrderedPairLabel selected i).2)

/-- The existing raw-bracket successor is an instance of the same recursion. -/
theorem nonempty_simsMarkedOrdinaryLayerStepWith_raw [Finite G] {n b : ℕ}
    (hG : IsPGroup 2 G) (L : SimsMarkedOrdinaryLayer G n) (x : Fin b → G)
    (hx : closure (Set.range x) = ⊤) :
    Nonempty (SimsMarkedOrdinaryLayerStepWith L x (simsSuccessorPairLift (n := n))) := by
  obtain ⟨step⟩ := nonempty_simsMarkedOrdinaryLayerStep hG L x hx
  exact ⟨⟨step.next, step.selected, step.mark_eq⟩⟩

section Recursion

/-- Start with the specified weight-three marking. Each later layer uses
the selected lift from the same step as its recorded pair code. -/
noncomputable def simsSortedThirdTail {b : ℕ} (x : Fin b → G)
    (lift : ∀ n, simsOrdinaryCentralTerm G n → G → simsOrdinaryCentralTerm G (n + 1))
    (advance : ∀ n (L : SimsMarkedOrdinaryLayer G (n + 2)),
      Nonempty (SimsMarkedOrdinaryLayerStepWith L x (lift (n + 2))))
    (third : SimsMarkedOrdinaryLayer G 2) : (n : ℕ) → SimsMarkedOrdinaryLayer G (n + 2)
  | 0 => third
  | n + 1 => (Classical.choice (advance n (simsSortedThirdTail x lift advance third n))).next

variable {b : ℕ} (x : Fin b → G)
variable (lift : ∀ n, simsOrdinaryCentralTerm G n → G → simsOrdinaryCentralTerm G (n + 1))
variable (advance : ∀ n (L : SimsMarkedOrdinaryLayer G (n + 2)),
  Nonempty (SimsMarkedOrdinaryLayerStepWith L x (lift (n + 2))))

/-- Recover the pair code and raw lift equation of the actual successor. -/
noncomputable def simsSortedThirdTail_step (third : SimsMarkedOrdinaryLayer G 2) (n : ℕ) :
    SimsMarkedOrdinaryLayerStepWith (simsSortedThirdTail x lift advance third n) x (lift (n + 2)) :=
  Classical.choice (advance n (simsSortedThirdTail x lift advance third n))

/-- The step's recorded successor is the next layer in the same sequence. -/
theorem simsSortedThirdTail_step_next (third : SimsMarkedOrdinaryLayer G 2) (n : ℕ) :
    (simsSortedThirdTail_step x lift advance third n).next =
      simsSortedThirdTail x lift advance third (n + 1) := rfl

end Recursion

section Ambient

variable [Group.IsNilpotent G]
variable (C : Subgroup G)
variable (h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2)
variable {b : ℕ} (x : Fin b → C)
variable (lift : ∀ n, simsOrdinaryCentralTerm C n → C → simsOrdinaryCentralTerm C (n + 1))
variable (advance : ∀ n (L : SimsMarkedOrdinaryLayer C (n + 2)),
  Nonempty (SimsMarkedOrdinaryLayerStepWith L x (lift (n + 2))))

/-- The first three ambient markings are retained literally. Later
markings are computed from the prescribed third layer inside the core. -/
noncomputable def simsCoreGlobalLayersFromThird
    (first : SimsMarkedOrdinaryLayer G 0) (second : SimsMarkedOrdinaryLayer G 1)
    (third : SimsMarkedOrdinaryLayer G 2) : (n : ℕ) → SimsMarkedOrdinaryLayer G n
  | 0 => first
  | 1 => second
  | 2 => third
  | n + 3 =>
      (simsSortedThirdTail x lift advance (third.toCore C h₂) (n + 1)).transport
        (simsCoreTermEquiv C h₂ (n + 2)) (simsCoreLayerEquiv C h₂ (n + 2))
        (simsCoreLayerEquiv_project C h₂ (n + 2))

/-- Flatten the prescribed first, second, and third markings and their
core successors. The last possible positive weight is the ambient
nilpotency class. -/
theorem exists_simsGlobalStoredChart_of_prescribedThird [Finite G]
    (first : SimsMarkedOrdinaryLayer G 0) (second : SimsMarkedOrdinaryLayer G 1)
    (third : SimsMarkedOrdinaryLayer G 2) :
    let layers := simsCoreGlobalLayersFromThird C h₂ x lift advance first second third
    let N := Group.nilpotencyClass G
    ∃ hN : ∀ j, N ≤ j → (layers j).size = 0,
      let L := simsFlattenedWeightLayout (k := 1) (L := N) Nat.zero_lt_one (simsMarkedWeightSize layers)
        (simsMarkedWeightSize_zero_outside layers N hN)
      let X := simsGlobalActualChart_of_layers layers N hN
      let m := Fintype.card (SimsFlatWeightSlot 1 N (simsMarkedWeightSize layers))
      ∃ Y : SimsStoredWeightChart G L (List.finRange m),
        Y.actual = X ∧ (∀ a b, Y.power a b < X.rawRadix b) ∧
        ∀ a b c, Y.bracket a b c < X.rawRadix c := by
  let layers := simsCoreGlobalLayersFromThird C h₂ x lift advance first second third
  have hN (j : ℕ) (hj : Group.nilpotencyClass G ≤ j) : (layers j).size = 0 :=
    (layers j).size_eq_zero_of_term_eq_bot (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hj)
  exact ⟨hN, exists_simsGlobalStoredChart_of_layers layers _ hN⟩

end Ambient

end Erdos1160.Higman
