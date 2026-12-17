module

public import Erdos1160.HigmanSimsDefectStoredChartRows
public import Erdos1160.HigmanSimsHomogeneousRowMarks

/-!
# Core row checks on the actual stored Sims chart
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup

attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H] {n ξ s : ℕ}
variable {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}
variable {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord}

/-- Once the currently charged and recovered core-input rows agree,
the defect annihilates the full additive span of the marked core. -/
theorem SimsDefectSystem.operation_coreRows_of_chartRows (S : SimsDefectSystem G H ξ)
    {cut : ℕ} (P : SimsStoredChartPrefix X Y cut ξ)
    (hmarks : ∀ a ha, SimsOneExcessPreserves ha (S.cut a ha).high X Y)
    (core : Fin s → Fin n) (hw : ∀ a, layout.weight (core a) = 1)
    (hcurrent : ∀ (a : Fin s) (p q : Fin n), p < q → (p = core a ∨ q = core a) →
      ∀ t, layout.weight t = layout.weight p + layout.weight q + ξ → X.bracket p q t = Y.bracket p q t) :
    AddSubgroup.closure (Set.range fun a => Y.actual.homogeneousMark 1 (core a) (hw a).ge) ≤
      simsHomogeneousRowAnnihilator S.operation 1 := by
  let marks (j : ℕ) := Set.range fun b : Fin (layout.layerSize j) =>
    Y.actual.homogeneousMark j (layout.locate j b) (layout.locate_weight j b).ge
  apply simsHomogeneous_coreRows_of_marks S.operation _ marks Y.actual.homogeneousMarks_generate
  rintro _ ⟨a, rfl⟩ j hj _ ⟨b, rfl⟩
  let p := core a
  let q := layout.locate j b
  have hp : layout.weight p = 1 := hw a
  have hq : layout.weight q = j := layout.locate_weight j b
  by_cases hlt : p < q
  · apply S.operation_eq_zero_of_chartRow P hmarks Nat.zero_lt_one hj p q hlt hp hq
    intro t ht
    exact hcurrent a p q hlt (Or.inl rfl) t (by simpa only [hp, hq] using ht)
  · by_cases hgt : q < p
    · have hr := S.operation_eq_zero_of_chartRow P hmarks hj Nat.zero_lt_one q p hgt hq hp
        (fun t ht => hcurrent a q p hgt (Or.inr rfl) t (by simpa only [hp, hq] using ht))
      have hs := S.operation_skew 1 j
        (Y.actual.homogeneousMark 1 p hp.ge) (Y.actual.homogeneousMark j q hq.ge)
      simpa only [hr, map_zero, neg_zero] using hs
    · have he : p = q := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      have hq' : layout.weight p = j := (congrArg layout.weight he).trans hq
      have hmark : Y.actual.homogeneousMark j p hq'.ge = Y.actual.homogeneousMark j q hq.ge := by
        apply congrArg Additive.ofMul
        apply Subtype.ext
        exact congrArg (fun t => simsWeightProjection H (j + 1) (Y.actual.mark t : H)) he
      have hself (d : ℕ) (hd : layout.weight p = d) :
          S.operation 1 d (Y.actual.homogeneousMark 1 p hp.ge) (Y.actual.homogeneousMark d p hd.ge) = 0 := by
        have he' : d = 1 := hd.symm.trans hp
        cases he'
        exact S.operation_self 1 _
      change S.operation 1 j (Y.actual.homogeneousMark 1 p hp.ge) (Y.actual.homogeneousMark j q hq.ge) = 0
      rw [← hmark]
      exact hself j hq'

end Erdos1160.Higman
