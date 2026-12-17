module

public import Erdos1160.HigmanSimsReferenceLayerTransport
public import Erdos1160.HigmanSimsActualHomogeneousPropagation
public import Mathlib.Data.Finset.Max

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

attribute [local instance] simsReadLayerCommGroup

variable {G H R : Type*} [Group G] [Group H] [Group R] {n ξ : ℕ}
variable {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}
variable {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord}
variable {Z : SimsStoredWeightChart R layout ord}

/-- One fixed reference and one fixed core element control the difference of two
outside rows, even when the reference has different current inner digits. -/
theorem simsReferenceAdjoint_sliceDifference {C : ℕ} (P : SimsStoredChartPrefix X Y C ξ) (hξ : 0 < ξ)
    (S : SimsDefectSystem G H ξ) (hs : ∀ a ha, SimsOneExcessPreserves ha (S.cut a ha).high X Y)
    {T : SimsDefectSystem H R ξ} (A : SimsReferenceLayers T Y Z)
    {J : Type*} (core : J → Fin n) (hw : ∀ j, layout.weight (core j) = 1)
    (coreY : AddSubgroup (SimsReadAddLayer H 1))
    (hY : coreY = AddSubgroup.closure (Set.range fun j => Y.actual.homogeneousMark 1 (core j) (hw j).ge))
    (hcore : coreY ≤ simsHomogeneousRowAnnihilator S.operation 1)
    (h₂ : AddSubgroup.closure {v : SimsReadAddLayer H 2 | ∃ x ∈ coreY, ∃ y ∈ coreY,
      simsRightHomogeneousBracket H 1 1 x y = v} = ⊤)
    (hstep : ∀ i, 2 ≤ i → AddSubgroup.closure {v : SimsReadAddLayer H (i + 1) |
      ∃ x : SimsReadAddLayer H i, ∃ y ∈ coreY, simsRightHomogeneousBracket H i 1 x y = v} = ⊤)
    (h : SimsReadAddLayer R 1)
    (hh : h ∈ AddSubgroup.closure (Set.range fun j => Z.actual.homogeneousMark 1 (core j) (hw j).ge))
    (p q : Fin n) (hpq : p < q) (hp : layout.weight p = 1) (hq : layout.weight q = 1) :
    simsRightHomogeneousBracket R 1 (2 + ξ) h
      (Z.actual.sliceValue (2 + ξ) ord (Y.bracket p q) - Z.actual.sliceValue (2 + ξ) ord (X.bracket p q)) = 0 := by
  have hmove := A.map_core core hw
  rw [← hY] at hmove
  rw [← hmove] at hh
  obtain ⟨hY', hY'mem, hh'⟩ := AddSubgroup.mem_map.mp hh
  have hcore' (x : SimsReadAddLayer H 1) (hx : x ∈ coreY) : x ∈ simsHomogeneousRowAnnihilator S.operation 1 := hcore hx
  have cres := S.operation_coreConsequences hξ (coreY : Set (SimsReadAddLayer H 1)) hcore' h₂ hstep
  have hpair := cres.2 (Y.actual.homogeneousMark 1 p hp.ge) (Y.actual.homogeneousMark 1 q hq.ge) hY' hY'mem
  have hread := S.operation_eq_sliceValue_sub P hs Nat.zero_lt_one Nat.zero_lt_one p q hpq hp hq
  rw [hread] at hpair
  let u := 2 + ξ
  have hu : 0 < u := by dsimp [u]; omega
  have hm := A.map_bracket Nat.zero_lt_one hu hY'
    (Y.actual.sliceValue u ord (Y.bracket p q) - Y.actual.sliceValue u ord (X.bracket p q))
  rw [hpair, map_zero, map_sub, A.map_slice hu, A.map_slice hu] at hm
  change A.addEquiv 1 Nat.zero_lt_one hY' = h at hh'
  rw [hh'] at hm
  exact hm.symm

/-- Maximize the image order among all elements of the fixed additive core. -/
theorem exists_simsReferenceMaxAdjoint [Finite R] (K : AddSubgroup (SimsReadAddLayer R 1)) (u : ℕ) :
    ∃ h : K, ∀ h' : K,
      Nat.card (simsRightHomogeneousBracket R 1 u (h' : SimsReadAddLayer R 1)).range ≤
        Nat.card (simsRightHomogeneousBracket R 1 u (h : SimsReadAddLayer R 1)).range := by
  classical
  let := Fintype.ofFinite K
  let f (x : K) := Nat.card (simsRightHomogeneousBracket R 1 u (x : SimsReadAddLayer R 1)).range
  obtain ⟨h, _, hh⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨h, fun x => hh x (Finset.mem_univ x)⟩

end Erdos1160.Higman
