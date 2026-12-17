module

public import Erdos1160.HigmanSimsDefectCoreChartRows

meta import Lean.Elab.Tactic.Omega

/-!
# Recovering the uncharged core rows of the actual homogeneous defect
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
variable [Group.IsNilpotent G] [Group.IsNilpotent H]
variable {n ξ s r : ℕ} {layout : SimsWeightChartLayout n 1}
variable {X : SimsStoredWeightChart G layout (List.finRange n)}
variable {Y : SimsStoredWeightChart H layout (List.finRange n)}

/-- The checked mixed-fiber recovery gives equality at every ambient
label of the new weight, from equality only at the selected pair positions. -/
theorem simsOneExcess_actualMixedCurrentRows_eq
    (P : SimsStoredChartPrefix X Y (3 + ξ + 1) ξ)
    (core : Fin s → Fin n) (lower : Fin r → Fin n) (a b : Fin r → Fin s)
    (hab : ∀ j, a j < b j)
    (hw : ∀ k, layout.weight (core k) = 1) (hl : ∀ j, layout.weight (lower j) = 2)
    (hcharge : ∀ t u, core t < core u → ∀ p, layout.weight p = 2 + ξ →
      X.bracket (core t) (core u) p = Y.bracket (core t) (core u) p)
    (hcover : ∀ p : Fin (layout.layerSize 2), ∃ j, lower j = layout.locate 2 p)
    (hseed : ∀ j, simsWeightProjection G 3 (X.actual.mark (lower j) : G) =
      simsWeightProjection G 3 ⁅(X.actual.mark (core (a j)) : G), (X.actual.mark (core (b j)) : G)⁆)
    (hbx : ∀ k j p, layout.weight p ≤ 3 + ξ →
      X.bracket (lower j) (core k) p < X.actual.rawRadix p)
    (hby : ∀ k j p, layout.weight p ≤ 3 + ξ →
      Y.bracket (lower j) (core k) p < Y.actual.rawRadix p)
    (hselected : ∀ k j, k ≤ b j → ∀ p, layout.weight p = 3 + ξ →
      X.bracket (lower j) (core k) p = Y.bracket (lower j) (core k) p) :
    ∀ k j p, layout.weight p = 3 + ξ →
      X.bracket (lower j) (core k) p = Y.bracket (lower j) (core k) p := by
  let T := simsOneExcessTail layout 3
  have hcut : 3 ≤ 3 + ξ := Nat.le_add_right 3 ξ
  have hweight (t : Fin (T.layerSize (3 + ξ))) :
      layout.weight (T.label (T.locate (3 + ξ) t)) = 3 + ξ := by
    rw [T.label_locate_eq hcut, layout.locate_weight]
  have hall := simsOneExcess_actualMixedRows_eq X Y P core lower a b hab hw hl
    hcharge hcover hseed hbx hby
    (fun k j h => funext fun t => hselected k j h _ (hweight t))
  intro k j p hp
  have he : ∃ t : Fin (layout.layerSize (3 + ξ)), layout.locate (3 + ξ) t = p := by
    rw [← hp]
    exact layout.locate_cover p
  obtain ⟨t, ht⟩ := he
  let u := Fin.cast (T.layerSize_eq hcut).symm t
  have huu : T.layerCast hcut u = t := Fin.ext rfl
  have hu : T.label (T.locate (3 + ξ) u) = p := by
    rw [T.label_locate_eq hcut, huu, ht]
  have hout := congrFun (hall k j) u
  change X.bracket (lower j) (core k) (T.label (T.locate (3 + ξ) u)) =
    Y.bracket (lower j) (core k) (T.label (T.locate (3 + ξ) u)) at hout
  rw [hu] at hout
  exact hout

/-- The paid first-layer rows, the selected weight-two rows and the full
higher predecessor rows force actual core row annihilation. -/
theorem SimsDefectSystem.operation_coreRows_of_selectedChartRows (S : SimsDefectSystem G H ξ)
    (P : SimsStoredChartPrefix X Y (3 + ξ + 1) ξ)
    (hmarks : ∀ i hi, SimsOneExcessPreserves hi (S.cut i hi).high X Y)
    (core : Fin s → Fin n) (lower : Fin r → Fin n) (a b : Fin r → Fin s)
    (hab : ∀ j, a j < b j)
    (hw : ∀ k, layout.weight (core k) = 1) (hl : ∀ j, layout.weight (lower j) = 2)
    (hcover : ∀ p : Fin (layout.layerSize 2), ∃ j, lower j = layout.locate 2 p)
    (hseed : ∀ j, simsWeightProjection G 3 (X.actual.mark (lower j) : G) =
      simsWeightProjection G 3 ⁅(X.actual.mark (core (a j)) : G), (X.actual.mark (core (b j)) : G)⁆)
    (hbx : ∀ k j p, layout.weight p ≤ 3 + ξ →
      X.bracket (lower j) (core k) p < X.actual.rawRadix p)
    (hby : ∀ k j p, layout.weight p ≤ 3 + ξ →
      Y.bracket (lower j) (core k) p < Y.actual.rawRadix p)
    (hfirst : ∀ (k : Fin s) (p q : Fin n), p < q → layout.weight p = 1 → layout.weight q = 1 →
      (p = core k ∨ q = core k) → ∀ t, layout.weight t = 2 + ξ → X.bracket p q t = Y.bracket p q t)
    (hselected : ∀ k j, k ≤ b j → ∀ p, layout.weight p = 3 + ξ →
      X.bracket (lower j) (core k) p = Y.bracket (lower j) (core k) p)
    (hhigher : ∀ (k : Fin s) (p : Fin n), 3 ≤ layout.weight p →
      ∀ t, layout.weight t = layout.weight p + 1 + ξ →
        X.bracket p (core k) t = Y.bracket p (core k) t) :
    AddSubgroup.closure (Set.range fun k => Y.actual.homogeneousMark 1 (core k) (hw k).ge) ≤
      simsHomogeneousRowAnnihilator S.operation 1 := by
  have hcharge (t u : Fin s) (h : core t < core u) (p : Fin n) (hp : layout.weight p = 2 + ξ) :=
    hfirst t (core t) (core u) h (hw t) (hw u) (Or.inl rfl) p hp
  have hmixed := simsOneExcess_actualMixedCurrentRows_eq P core lower a b hab hw hl hcharge hcover hseed
    hbx hby hselected
  apply S.operation_coreRows_of_chartRows P hmarks core hw
  rintro k p q hpq (rfl | rfl) t ht
  · have hq : layout.weight q = 1 :=
      le_antisymm ((layout.antitone_weight hpq.le).trans (hw k).le) (layout.min_weight q)
    exact hfirst k _ q hpq (hw k) hq (Or.inl rfl) t (by simpa only [hw k, hq] using ht)
  · by_cases hp : layout.weight p = 1
    · exact hfirst k p _ hpq hp (hw k) (Or.inr rfl) t (by simpa only [hp, hw k] using ht)
    · by_cases hp' : layout.weight p = 2
      · have he : ∃ u : Fin (layout.layerSize 2), layout.locate 2 u = p := by
          rw [← hp']
          exact layout.locate_cover p
        obtain ⟨u, hu⟩ := he
        obtain ⟨j, hj⟩ := hcover u
        rw [← hu, ← hj]
        exact hmixed k j t (by simpa only [hp', hw k] using ht)
      · exact hhigher k p (by have := layout.min_weight p; omega) t (by simpa only [hw k] using ht)

end Erdos1160.Higman
