module

public import Erdos1160.HigmanSimsSelectedThirdLayerPivots

import Mathlib.Tactic.Group

/-!
# Actual defining lifts in the stored inverse-first convention
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

variable {G : Type*} [Group G]

/-- The defining lift uses the exact commutator written by the global stored
chart. It has the same ordinary leading image as the raw bracket. -/
def simsInverseFirstSuccessorLift {n : ℕ} (u : simsOrdinaryCentralTerm G n) (x : G) :
    simsOrdinaryCentralTerm G (n + 1) :=
  simsSuccessorPairLift u⁻¹ x⁻¹

@[simp]
theorem simsOrdinaryLayerProject_inverseFirstSuccessorLift {n : ℕ}
    (u : simsOrdinaryCentralTerm G n) (x : G) :
    simsOrdinaryLayerProject G (n + 1) (simsInverseFirstSuccessorLift u x) =
      simsOrdinaryLayerProject G (n + 1) (simsSuccessorPairLift u x) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  change ⁅(u : G)⁻¹, x⁻¹⁆ / ⁅(u : G), x⁆ ∈ simsOrdinaryCentralTerm G (n + 2)
  have he : ⁅(u : G)⁻¹, x⁻¹⁆ / ⁅(u : G), x⁆ = ⁅((u : G) * x)⁻¹, ⁅(u : G), x⁆⁆ := by
    simp only [div_eq_mul_inv, commutatorElement_def]
    group
  rw [he]
  change ⁅((u : G) * x)⁻¹, ⁅(u : G), x⁆⁆ ∈ ⁅simsOrdinaryCentralTerm G (n + 1), (⊤ : Subgroup G)⁆
  rw [commutator_comm]
  exact commutator_mem_commutator (mem_top _) (simsSuccessorPairLift u x).property

/-- Changing actual representatives within their ordinary factor preserves a
marking's generation, ordering, and consecutive relative indices. -/
def SimsMarkedOrdinaryLayer.replaceRepresentatives {n : ℕ}
    (M : SimsMarkedOrdinaryLayer G n) (v : Fin M.size → simsOrdinaryCentralTerm G n)
    (hv : ∀ j, simsOrdinaryLayerProject G n (v j) = simsOrdinaryLayerProject G n (M.mark j)) :
    SimsMarkedOrdinaryLayer G n := by
  have he : simsOrdinaryLayerProject G n ∘ v = simsOrdinaryLayerProject G n ∘ M.mark := funext hv
  refine ⟨M.size, v, M.radixExponent, M.radix_pos, ?_, fun j => ?_⟩
  · rw [he]
    exact M.generates
  · rw [he]
    exact M.relIndex j

/-- The same restricted third-layer pivot code admits exact inverse-first
defining lifts, with no change to any ordered relative radix. -/
theorem exists_simsSelectedThirdLayerInverseFirstPivots [Finite G]
    (hG : IsPGroup 2 G) {s : ℕ}
    (L : SimsMarkedOrdinaryLayer G 1) (x : Fin s → G) (b : Fin L.size → Fin s)
    (hgen : closure (Set.range fun p : {p : Fin L.size × Fin s // p.2 ≤ b p.1} =>
      simsSuccessorPairMark (L.mark p.val.1) (x p.val.2)) = ⊤) :
    ∃ (M : SimsMarkedOrdinaryLayer G 2)
      (sel : SimsOrderedSelection (simsSelectedThirdPositions b).card M.size),
      M.size = Group.rank (SimsOrdinaryLayer G 2) ∧
      ∀ j,
        let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
        M.mark j = simsInverseFirstSuccessorLift (L.mark p.1) (x p.2) := by
  obtain ⟨M, sel, hsize, hmark⟩ := exists_simsSelectedThirdLayerPivots hG L x b hgen
  let v (j : Fin M.size) : simsOrdinaryCentralTerm G 2 :=
    let p := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel j)
    simsInverseFirstSuccessorLift (L.mark p.1) (x p.2)
  have hv (j : Fin M.size) : simsOrdinaryLayerProject G 2 (v j) = simsOrdinaryLayerProject G 2 (M.mark j) := by
    have he := congrArg (simsOrdinaryLayerProject G 2) (hmark j)
    rw [he]
    exact simsOrdinaryLayerProject_inverseFirstSuccessorLift _ _
  exact ⟨M.replaceRepresentatives v hv, sel, hsize, fun _ => rfl⟩

end Erdos1160.Higman
