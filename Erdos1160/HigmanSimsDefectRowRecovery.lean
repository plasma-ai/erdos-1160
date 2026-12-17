module

public import Erdos1160.HigmanSimsDefectStoredChartRows
public import Erdos1160.HigmanSimsActualNextCutDigits
public import Erdos1160.HigmanSimsNextCutStoredRowRead

meta import Lean.Elab.Tactic.Omega

/-!
# Recovering a bounded stored bracket row from the actual defect
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H]

/-- Vanishing of the named character is exactly matching at the high cut. -/
theorem SimsSplitReadCut.read_eq_one_iff_high {S : Subgroup (G × H)} {m ξ : ℕ}
    (T : SimsSplitReadCut S m ξ) (hm : 0 < m) (v : S) :
    T.read hm v = 1 ↔ (v : G × H) ∈ simsWeightMatchedAtCut T.high := by
  refine ⟨?_, T.read_high hm v⟩
  intro h
  apply (simsMatchedFirstDefect_eq_one_iff_high T.low T.high T.trunc hm
    (Subgroup.inclusion T.inside v)).mp
  let E := simsWeightStripNextKernelEquiv H (Nat.le_add_right m ξ)
  apply E.symm.injective
  exact h.trans (map_one E.symm).symm

private theorem SimsStoredWeightChart.bracket_eq_tailWord {n m : ℕ}
    {layout : SimsWeightChartLayout n 1} (X : SimsStoredWeightChart G layout (List.finRange n))
    (p q : Fin n) (hpq : p < q) (hm : 0 < m) (hw : m = layout.weight p + layout.weight q) :
    let T := simsOneExcessTail layout m
    inverseFirstCommutator (X.actual.mark p : G) (X.actual.mark q : G) =
      (simsWeightSubgroup G m).subtype (evalPowerWord (T.restrictActual hm X.actual).mark
        (simsStoredCoefficientWord (List.finRange T.length) (X.bracket p q ∘ T.label))) := by
  dsimp only
  let T := simsOneExcessTail layout m
  have h := congrArg (simsWeightSubgroup G 1).subtype (X.bracket_realized p q hpq)
  simp only [map_evalPowerWord, inverseFirstCommutator, map_commutatorElement,
    map_inv, Function.comp_def, Subgroup.subtype_apply] at h
  refine h.trans ?_
  change _ = (simsWeightSubgroup G m).subtype (evalPowerWord (T.restrictActual hm X.actual).mark _)
  rw [map_evalPowerWord, ← simsRestrictStoredOrder_finRange T.label]
  symm
  refine simsEvalStoredWord_restrict T.label.toEmbedding (fun a => (X.actual.mark a : G))
    (fun a => ((T.restrictActual hm X.actual).mark a : G)) (fun _ => rfl)
    (List.finRange n) (X.bracket p q) ?_
  intro a ha
  apply X.bracket_weight p q a
  rw [← hw]
  exact lt_of_not_ge fun h => ha ((T.mem_range_label a).mpr h)

/-- In a bounded stored row, a zero actual defect forces equality of the digits
at the current weight. -/
theorem SimsDefectSystem.chartRow_eq_of_operation_eq_zero
    [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    {n ξ i j : ℕ} {layout : SimsWeightChartLayout n 1}
    {X : SimsStoredWeightChart G layout (List.finRange n)}
    {Y : SimsStoredWeightChart H layout (List.finRange n)}
    (S : SimsDefectSystem G H ξ) (P : SimsStoredChartPrefix X Y (i + j + ξ + 1) ξ)
    (hmarks : ∀ a ha, SimsOneExcessPreserves ha (S.cut a ha).high X Y)
    (hi : 0 < i) (hj : 0 < j) (p q : Fin n) (hpq : p < q)
    (hp : layout.weight p = i) (hq : layout.weight q = j)
    (hbx : ∀ a, layout.weight a ≤ i + j + ξ → X.bracket p q a < X.actual.rawRadix a)
    (hby : ∀ a, layout.weight a ≤ i + j + ξ → Y.bracket p q a < Y.actual.rawRadix a)
    (hzero : S.operation i j (Y.actual.homogeneousMark i p hp.ge)
      (Y.actual.homogeneousMark j q hq.ge) = 0)
    (t : Fin n) (ht : layout.weight t = i + j + ξ) :
    X.bracket p q t = Y.bracket p q t := by
  let m := i + j
  let c := m + ξ
  have hm : 0 < m := Nat.add_pos_left hi j
  have hmw : m = layout.weight p + layout.weight q := by rw [hp, hq]
  let T := simsOneExcessTail layout m
  let U := T.restrictActual hm X.actual
  let V := T.restrictActual hm Y.actual
  let E := (S.cut m hm).high
  let χ := (S.cut m hm).read hm
  have hx := simsStoredChart_pair_mem hi (S.cut i hi).high (hmarks i hi) p hp.ge
  have hy := simsStoredChart_pair_mem hj (S.cut j hj).high (hmarks j hj) q hq.ge
  let x : S.F i := ⟨simsOneExcessPair X Y p, S.high_le i hi hx⟩
  let y : S.F j := ⟨simsOneExcessPair X Y q, S.high_le j hj hy⟩
  let z := simsFilteredCommutator S.anti S.bracket hi hj le_rfl x⁻¹ y⁻¹
  rw [S.operation_read hi hj _ _ x y hx hy rfl rfl] at hzero
  have hread := congrArg Additive.toMul hzero
  change χ (simsFilteredCommutator S.anti S.bracket hi hj le_rfl x y) = 1 at hread
  rw [← simsFilteredChar_inverseFirst S.anti S.bracket hi hj χ (S.kills_next m hm) x y] at hread
  have hz := ((S.cut m hm).read_eq_one_iff_high hm z).mp hread
  obtain ⟨_, a, ha, hb⟩ := mem_simsMatchedPairs.mp hz
  let rx := X.bracket p q ∘ T.label
  let ry := Y.bracket p q ∘ T.label
  let L := simsWeightStripMap G m (c + 1) (evalPowerWord U.mark (simsStoredCoefficientWord (List.finRange T.length) rx))
  let R := simsWeightStripMap H m (c + 1) (evalPowerWord V.mark (simsStoredCoefficientWord (List.finRange T.length) ry))
  have hL : a = L := Subtype.ext (ha.trans (congrArg (simsWeightProjection G (c + 1))
    (X.bracket_eq_tailWord p q hpq hm hmw)))
  have hR : E a = R := Subtype.ext (hb.trans (congrArg (simsWeightProjection H (c + 1))
    (Y.bracket_eq_tailWord p q hpq hm hmw)))
  have he : E L = R := (congrArg E hL).symm.trans hR
  have hblocks (d : ℕ) (hmd : m ≤ d) (hd : d < c + 1) :
      List.ofFn (U.radixExponent d) = List.ofFn (V.radixExponent d) :=
    (T.restrictActual_blocks hm X.actual hmd).trans
      ((P.layer_blocks d (hm.trans_le hmd) hd).trans (T.restrictActual_blocks hm Y.actual hmd).symm)
  have hrx (a : Fin T.length) (ha : (T.layout hm).weight a ≤ c) : rx a < U.rawRadix a := by
    rw [T.restrictActual_rawRadix hm X.actual]
    exact hbx (T.label a) ha
  have hry (a : Fin T.length) (ha : (T.layout hm).weight a ≤ c) : ry a < V.rawRadix a := by
    rw [T.restrictActual_rawRadix hm Y.actual]
    exact hby (T.label a) ha
  have hc : m ≤ c := Nat.le_add_right m ξ
  obtain ⟨a, ha⟩ := (T.mem_range_label t).mpr (show m ≤ layout.weight t by rw [ht]; exact hc)
  have haweight : (T.layout hm).weight a = c := (congrArg layout.weight ha).trans ht
  obtain ⟨u, hu⟩ := (T.layout hm).locate_of_weight haweight
  obtain ⟨coeff, _, hcoeff, _⟩ := V.exists_nextCut_digitEvaluator (S.cut m hm).low E (S.cut m hm).trunc
  have hdecoded := congrArg (fun z => (coeff z u).val) he
  rw [U.nextCut_decode_transportedStoredRow V hc E (hmarks m hm) hblocks coeff hcoeff rx hrx u,
    V.nextCut_decode_storedRow hc coeff hcoeff ry hry] at hdecoded
  change X.bracket p q (T.label ((T.layout hm).locate c u)) =
    Y.bracket p q (T.label ((T.layout hm).locate c u)) at hdecoded
  simpa only [hu, ha] using hdecoded

/-- At one excess, the first-layer rows and vanishing of the higher defect
rows recover every stored bracket coefficient of that excess. -/
theorem SimsDefectSystem.currentRows_eq_of_highRows
    [Finite G] [Finite H] [Group.IsNilpotent G] [Group.IsNilpotent H]
    {n ξ cut : ℕ} {layout : SimsWeightChartLayout n 1}
    {X : SimsStoredWeightChart G layout (List.finRange n)}
    {Y : SimsStoredWeightChart H layout (List.finRange n)}
    (S : SimsDefectSystem G H ξ) (P : SimsStoredChartPrefix X Y cut ξ)
    (hweight : ∀ t, layout.weight t < cut)
    (hmarks : ∀ a ha, SimsOneExcessPreserves ha (S.cut a ha).high X Y)
    (hbx : ∀ p q, p < q → ∀ t, X.bracket p q t < X.actual.rawRadix t)
    (hby : ∀ p q, p < q → ∀ t, Y.bracket p q t < Y.actual.rawRadix t)
    (hfirst : ∀ p q, p < q → layout.weight p = 1 → layout.weight q = 1 →
      ∀ t, layout.weight t = 2 + ξ → X.bracket p q t = Y.bracket p q t)
    (hhigh : ∀ i, 2 ≤ i → ∀ x : SimsReadAddLayer H i,
      x ∈ simsHomogeneousRowAnnihilator S.operation i) :
    ∀ p q, p < q → ∀ t, layout.weight t = layout.weight p + layout.weight q + ξ →
      X.bracket p q t = Y.bracket p q t := by
  intro p q hpq t ht
  have hi : 0 < layout.weight p := layout.min_weight p
  have hj : 0 < layout.weight q := layout.min_weight q
  by_cases hp : layout.weight p = 1
  · have hq := le_antisymm ((layout.antitone_weight hpq.le).trans hp.le) (layout.min_weight q)
    exact hfirst p q hpq hp hq t (by simpa only [hp, hq] using ht)
  have hp₂ : 2 ≤ layout.weight p := by omega
  have hcut : layout.weight p + layout.weight q + ξ + 1 ≤ cut := by
    rw [← ht]
    exact hweight t
  have P' : SimsStoredChartPrefix X Y (layout.weight p + layout.weight q + ξ + 1) ξ :=
    ⟨fun d hd hlt => P.layer_blocks d hd (hlt.trans_le hcut), P.power, P.bracket⟩
  have hzero := hhigh (layout.weight p) hp₂
    (Y.actual.homogeneousMark (layout.weight p) p le_rfl)
    (layout.weight q) hj (Y.actual.homogeneousMark (layout.weight q) q le_rfl)
  exact S.chartRow_eq_of_operation_eq_zero P' hmarks hi hj p q hpq rfl rfl
    (fun a _ => hbx p q hpq a) (fun a _ => hby p q hpq a) hzero t ht

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsDefectSystem.currentRows_eq_of_highRows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsDefectSystem.currentRows_eq_of_highRows
