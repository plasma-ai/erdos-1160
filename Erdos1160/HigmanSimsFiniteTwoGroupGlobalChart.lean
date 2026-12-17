module

public import Erdos1160.HigmanSimsGlobalChartFromLayers

/-!
# Initial markings and a global chart for every finite binary group
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G : Type*} [Group G] [Finite G]

/-- Choose the first-layer lifts from actual elements of the ambient group. -/
theorem nonempty_simsMarkedFirstLayer (hG : IsPGroup 2 G) : Nonempty (SimsMarkedOrdinaryLayer G 0) := by
  let Q := SimsOrdinaryLayer G 0
  let : CommGroup Q := { (inferInstance : Group Q) with
    mul_comm := (simsOrdinaryLayer_isMulCommutative G 0).is_comm.comm }
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := simsOrdinaryCentralTerm G 0
  let N := (simsOrdinaryCentralTerm G 1).subgroupOf A
  let q := simsOrdinaryLayerProject G 0
  let all := (Finite.equivFin A).symm
  have hQ : IsPGroup 2 Q := (hG.to_subgroup A).to_quotient N
  obtain ⟨m, hm⟩ := hQ.exists_card_eq
  have hs : Function.Surjective (q ∘ all) := (QuotientGroup.mk'_surjective N).comp all.surjective
  have hgen : closure (Set.range (q ∘ all)) = ⊤ := by
    rw [hs.range_eq, closure_univ]
  obtain ⟨s, _, r, _, hpos, hgen, _, hr, _⟩ :=
    exists_simsSortedLayerRadices_of_generating_tuple (q ∘ all) hgen hm
  let x (i : Fin (Group.rank Q)) := all (simsOrderedSelectionLabel s i)
  exact ⟨⟨Group.rank Q, x, r, hpos, hgen, hr⟩⟩

/-- Actual lifts generating the first ordinary factor generate the group. -/
theorem simsMarkedFirstLayer_generates (hG : IsPGroup 2 G) (first : SimsMarkedOrdinaryLayer G 0) :
    closure (Set.range fun a => (first.mark a : G)) = ⊤ := by
  let D := closure (Set.range fun a => (first.mark a : G))
  have hΦ : simsOrdinaryCentralTerm G 1 ≤ frattini G := by
    rw [← exponentTwoLayer_top_eq_frattini hG]
    exact le_sup_left
  apply frattini_nongenerating
  apply top_unique
  exact first.lifts_cover.trans (sup_le_sup_left hΦ D)

/-- Every actual finite binary group has a global triangular chart in
higher-weight order. This existence statement allows the first-layer tuple
as the core. A prescribed smaller core uses the separate core construction. -/
theorem exists_simsGlobalStoredChart_finite_two_group (hG : IsPGroup 2 G) :
    ∃ (n : ℕ) (layout : SimsWeightChartLayout n 1) (Y : SimsStoredWeightChart G layout (List.finRange n)),
      (∀ a b, Y.power a b < Y.actual.rawRadix b) ∧
      ∀ a b c, Y.bracket a b c < Y.actual.rawRadix c := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  obtain ⟨first⟩ := nonempty_simsMarkedFirstLayer hG
  let x (a : Fin first.size) : G := first.mark a
  have hx : closure (Set.range x) = ⊤ := simsMarkedFirstLayer_generates hG first
  obtain ⟨step⟩ := nonempty_simsMarkedOrdinaryLayerStep hG first x hx
  let C : Subgroup G := ⊤
  let xC (a : Fin first.size) : C := first.mark a
  have hxC : closure (Set.range xC) = ⊤ := by
    apply Subgroup.map_injective C.subtype_injective
    rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, Subgroup.range_subtype]
    exact hx
  have h₂ : simsOrdinaryCentralTerm G 1 ≤ C.lowerCentralSeries 1 ⊔ simsOrdinaryCentralTerm G 2 :=
    le_sup_left
  obtain ⟨N, hN, Y, hY, hpower, hbracket⟩ :=
    exists_simsGlobalStoredChart_of_prescribedCore hG C h₂ xC hxC first step.next
  refine ⟨_, _, Y, ?_⟩
  rw [hY]
  exact ⟨hpower, hbracket⟩

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.exists_simsGlobalStoredChart_finite_two_group' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_simsGlobalStoredChart_finite_two_group
