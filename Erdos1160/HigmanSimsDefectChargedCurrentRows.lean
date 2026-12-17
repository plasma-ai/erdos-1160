module

public import Erdos1160.HigmanSimsDefectExactPivotGeneration
public import Erdos1160.HigmanSimsAllOrdinaryGeneration
public import Erdos1160.HigmanSimsDefectSelectedCoreRows
public import Erdos1160.HigmanSimsDefectRowRecovery
public import Erdos1160.HigmanSimsActualHomogeneousPropagation
public import Erdos1160.HigmanSimsActualShiftedDefectChart

meta import Lean.Elab.Tactic.Omega

/-!
# Recovering the current Sims chart slice from the paid sites and fixed pivots
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H]
variable {n s ξ cut : ℕ} {layout : SimsWeightChartLayout n 1}
variable {X : SimsStoredWeightChart G layout (List.finRange n)}
variable {Y : SimsStoredWeightChart H layout (List.finRange n)}

private theorem currentFirst_eq_of_paidSite
    (core : Fin s ↪o Fin n) (a b : Fin (layout.layerSize 2) → Fin s)
    (hsecond : ∀ j, let unit := fun t => if t = layout.locate 2 j then 1 else 0
      X.bracket (core (a j)) (core (b j)) = unit ∧ Y.bracket (core (a j)) (core (b j)) = unit)
    (p q t : Fin n)
    (hpaid : (∀ j, (p, q) ≠ (core (a j), core (b j))) → X.bracket p q t = Y.bracket p q t) :
    X.bracket p q t = Y.bracket p q t := by
  by_cases he : ∃ j, (p, q) = (core (a j), core (b j))
  · obtain ⟨j, hj⟩ := he
    have hp : p = core (a j) := congrArg Prod.fst hj
    have hq : q = core (b j) := congrArg Prod.snd hj
    rw [hp, hq]
    exact congrFun ((hsecond j).1.trans (hsecond j).2.symm) t
  · exact hpaid fun j hj => he ⟨j, hj⟩

variable [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]

/-- Agreement on the paid inner sites and the fixed unit words makes
the actual defect vanish on the full additive core. -/
theorem SimsDefectSystem.operation_coreRows_of_paidSites
    (S : SimsDefectSystem G H ξ) (P : SimsStoredChartPrefix X Y (3 + ξ + 1) ξ)
    (hmarks : ∀ i hi, SimsOneExcessPreserves hi (S.cut i hi).high X Y)
    (core : Fin s ↪o Fin n) (hw : ∀ k, layout.weight (core k) = 1)
    (a b : Fin (layout.layerSize 2) → Fin s) (hab : ∀ j, a j < b j)
    (sel : SimsOrderedSelection (simsSelectedThirdPositions b).card (layout.layerSize 3))
    (hsecond : ∀ j, let unit := fun t => if t = layout.locate 2 j then 1 else 0
      X.bracket (core (a j)) (core (b j)) = unit ∧ Y.bracket (core (a j)) (core (b j)) = unit)
    (hthird : ∀ z, let q := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel z)
      let unit := fun t => if t = layout.locate 3 z then 1 else 0
      X.bracket (layout.locate 2 q.1) (core q.2) = unit ∧ Y.bracket (layout.locate 2 q.1) (core q.2) = unit)
    (hbx : ∀ p q, p < q → ∀ t, X.bracket p q t < X.actual.rawRadix t)
    (hby : ∀ p q, p < q → ∀ t, Y.bracket p q t < Y.actual.rawRadix t)
    (hfirstPaid : ∀ p q, p < q → layout.weight p = 1 → layout.weight q = 1 →
      (p ∈ Set.range core ∨ q ∈ Set.range core) →
      (∀ j, (p, q) ≠ (core (a j), core (b j))) →
      ∀ t, layout.weight t = 2 + ξ → X.bracket p q t = Y.bracket p q t)
    (hmixedPaid : ∀ k j, k ≤ b j →
      (∀ z, (j, k) ≠ simsSelectedThirdLabel b (simsOrderedSelectionLabel sel z)) →
      ∀ t, layout.weight t = 3 + ξ → X.bracket (layout.locate 2 j) (core k) t = Y.bracket (layout.locate 2 j) (core k) t)
    (hhigher : ∀ (k : Fin s) (p : Fin n), 3 ≤ layout.weight p →
      ∀ t, layout.weight t = layout.weight p + 1 + ξ → X.bracket p (core k) t = Y.bracket p (core k) t) :
    AddSubgroup.closure (Set.range fun k => Y.actual.homogeneousMark 1 (core k) (hw k).ge) ≤
      simsHomogeneousRowAnnihilator S.operation 1 := by
  let lower := layout.locate 2
  have hmixed (k : Fin s) (j : Fin (layout.layerSize 2)) (hk : k ≤ b j)
      (t : Fin n) (ht : layout.weight t = 3 + ξ) :
      X.bracket (lower j) (core k) t = Y.bracket (lower j) (core k) t := by
    by_cases he : ∃ z, (j, k) = simsSelectedThirdLabel b (simsOrderedSelectionLabel sel z)
    · obtain ⟨z, hz⟩ := he
      let site := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel z)
      have hj' : j = site.1 := congrArg Prod.fst hz
      have hk' : k = site.2 := congrArg Prod.snd hz
      rw [hj', hk']
      exact congrFun ((hthird z).1.trans (hthird z).2.symm) t
    · exact hmixedPaid k j hk (fun z hz => he ⟨z, hz⟩) t ht
  have hl (j : Fin (layout.layerSize 2)) : layout.weight (lower j) = 2 := layout.locate_weight 2 j
  have hlt (k : Fin s) (j : Fin (layout.layerSize 2)) : lower j < core k := by
    apply lt_of_not_ge
    intro h
    have hle := layout.antitone_weight h
    rw [hl, hw] at hle
    omega
  have hseed (j : Fin (layout.layerSize 2)) :
      simsWeightProjection G 3 (X.actual.mark (lower j) : G) =
        simsWeightProjection G 3 ⁅(X.actual.mark (core (a j)) : G), (X.actual.mark (core (b j)) : G)⁆ := by
    rw [← X.eq_mark_of_bracket_eq_single (core.strictMono (hab j)) (hsecond j).1]
    exact simsOneExcess_inverseFirst_leading _ _
  exact S.operation_coreRows_of_selectedChartRows P
      hmarks core lower a b hab hw hl (fun j => ⟨j, rfl⟩) hseed
      (fun k j t _ => hbx (lower j) (core k) (hlt k j) t) (fun k j t _ => hby (lower j) (core k) (hlt k j) t)
      (fun k p q hpq hp hq hsite t ht =>
        currentFirst_eq_of_paidSite core a b hsecond p q t
          (fun h => hfirstPaid p q hpq hp hq (hsite.imp (fun e => ⟨k, e.symm⟩) (fun e => ⟨k, e.symm⟩)) h t ht))
      hmixed hhigher

/-- Agreement on the paid current sites and the fixed unit words determines
every current bracket digit. The second marks give ordinary generation at all later degrees. -/
theorem SimsStoredChartPrefix.currentRows_eq_of_paidSites
    (P : SimsStoredChartPrefix X Y cut ξ) (hξ : 0 < ξ)
    (hweight : ∀ t, layout.weight t < cut)
    (core : Fin s ↪o Fin n) (hw : ∀ k, layout.weight (core k) = 1)
    (a b : Fin (layout.layerSize 2) → Fin s) (hab : ∀ j, a j < b j)
    (sel : SimsOrderedSelection (simsSelectedThirdPositions b).card (layout.layerSize 3))
    (hsecond : ∀ j, let unit := fun t => if t = layout.locate 2 j then 1 else 0
      X.bracket (core (a j)) (core (b j)) = unit ∧ Y.bracket (core (a j)) (core (b j)) = unit)
    (hthird : ∀ z, let q := simsSelectedThirdLabel b (simsOrderedSelectionLabel sel z)
      let unit := fun t => if t = layout.locate 3 z then 1 else 0
      X.bracket (layout.locate 2 q.1) (core q.2) = unit ∧ Y.bracket (layout.locate 2 q.1) (core q.2) = unit)
    (hbx : ∀ p q, p < q → ∀ t, X.bracket p q t < X.actual.rawRadix t)
    (hby : ∀ p q, p < q → ∀ t, Y.bracket p q t < Y.actual.rawRadix t)
    (hfirstPaid : ∀ p q, p < q → layout.weight p = 1 → layout.weight q = 1 →
      (∀ j, (p, q) ≠ (core (a j), core (b j))) →
      ∀ t, layout.weight t = 2 + ξ → X.bracket p q t = Y.bracket p q t)
    (hmixedPaid : ∀ k j, k ≤ b j →
      (∀ z, (j, k) ≠ simsSelectedThirdLabel b (simsOrderedSelectionLabel sel z)) →
      ∀ t, layout.weight t = 3 + ξ → X.bracket (layout.locate 2 j) (core k) t = Y.bracket (layout.locate 2 j) (core k) t)
    (hhigher : ∀ (k : Fin s) (p : Fin n), 3 ≤ layout.weight p →
      ∀ t, layout.weight t = layout.weight p + 1 + ξ → X.bracket p (core k) t = Y.bracket p (core k) t) :
    ∀ p q, p < q → ∀ t, layout.weight t = layout.weight p + layout.weight q + ξ →
      X.bracket p q t = Y.bracket p q t := by
  obtain ⟨S, hcompat⟩ := exists_simsDefectSystem_of_bounded_prefix P hweight
  have hmarks (i : ℕ) (hi : 0 < i) := (hcompat i hi).2
  let C := Set.range fun k => Y.actual.homogeneousMark 1 (core k) (hw k).ge
  have hcore : AddSubgroup.closure C ≤ simsHomogeneousRowAnnihilator S.operation 1 :=
    S.operation_coreRows_of_paidSites (P.allCuts_of_weight_lt hweight (3 + ξ + 1)) hmarks
      core hw a b hab sel hsecond hthird hbx hby
      (fun p q hpq hp hq _ => hfirstPaid p q hpq hp hq) hmixedPaid hhigher
  obtain ⟨h₂, hstep⟩ := Y.actual.coreBracket_generates_of_secondMarks core hw a b
    (fun j => Y.eq_mark_of_bracket_eq_single (core.strictMono (hab j)) (hsecond j).2)
  have hhigh := (S.operation_coreConsequences hξ C
    (fun x hx => hcore (AddSubgroup.subset_closure hx)) h₂ hstep).1
  exact S.currentRows_eq_of_highRows P hweight hmarks hbx hby
    (fun p q hpq hp hq t ht => currentFirst_eq_of_paidSite core a b hsecond p q t
      (fun h => hfirstPaid p q hpq hp hq h t ht)) hhigh

end Erdos1160.Higman
