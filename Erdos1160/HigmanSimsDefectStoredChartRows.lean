module

public import Erdos1160.HigmanSimsActualShiftedDefect
public import Erdos1160.HigmanSimsHomogeneousChartMarks
public import Erdos1160.HigmanSimsOneExcessChartAdapter

meta import Lean.Elab.Tactic.Omega

/-!
# Vanishing of a homogeneous defect from an actual charged bracket row
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H] {n ξ : ℕ}
variable {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}
variable {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord}

/-- A retained paired mark is in the matched subgroup whenever the
comparison preserves the retained marks. -/
theorem simsStoredChart_pair_mem {i c : ℕ} (hi : 0 < i)
    (E : simsWeightStrip G i c ≃* simsWeightStrip H i c) (hE : SimsOneExcessPreserves hi E X Y)
    (p : Fin n) (hp : i ≤ layout.weight p) :
    simsOneExcessPair X Y p ∈ simsWeightMatchedAtCut E := by
  let T := simsOneExcessTail layout i
  obtain ⟨q, rfl⟩ := (T.mem_range_label p).mpr hp
  let x := T.restrictMark hi X.actual q
  let y := T.restrictMark hi Y.actual q
  exact mem_simsMatchedPairs.mpr ⟨⟨x.property, y.property⟩, simsWeightStripMap G i c x,
    rfl, congrArg Subtype.val (hE q)⟩

/-- Prior digits and the one newly charged weight slice force the
corresponding marked pair to have zero actual homogeneous defect. -/
theorem SimsDefectSystem.operation_eq_zero_of_chartRow (S : SimsDefectSystem G H ξ)
    {cut i j : ℕ} (P : SimsStoredChartPrefix X Y cut ξ)
    (hmarks : ∀ a ha, SimsOneExcessPreserves ha (S.cut a ha).high X Y)
    (hi : 0 < i) (hj : 0 < j) (p q : Fin n) (hpq : p < q)
    (hp : layout.weight p = i) (hq : layout.weight q = j)
    (hcurrent : ∀ t, layout.weight t = i + j + ξ → X.bracket p q t = Y.bracket p q t) :
    S.operation i j (Y.actual.homogeneousMark i p hp.ge) (Y.actual.homogeneousMark j q hq.ge) = 0 := by
  let m := i + j
  let c := m + ξ + 1
  have hm : 0 < m := Nat.add_pos_left hi j
  let T := simsOneExcessTail layout m
  let E := (S.cut m hm).high
  let χ := (S.cut m hm).read hm
  have hx := simsStoredChart_pair_mem hi (S.cut i hi).high (hmarks i hi) p hp.ge
  have hy := simsStoredChart_pair_mem hj (S.cut j hj).high (hmarks j hj) q hq.ge
  let x : S.F i := ⟨simsOneExcessPair X Y p, S.high_le i hi hx⟩
  let y : S.F j := ⟨simsOneExcessPair X Y q, S.high_le j hj hy⟩
  let z := simsFilteredCommutator S.anti S.bracket hi hj le_rfl x⁻¹ y⁻¹
  have hzlow := (mem_simsMatchedPairs.mp ((S.cut m hm).inside z.property)).1
  let row : SimsStoredBracketRow (fun t => (X.actual.mark t : G)) (fun t => (Y.actual.mark t : H))
      layout.weight ord m ξ (x : G × H) (y : G × H) :=
    { coeff₀ := X.bracket p q
      coeff₁ := Y.bracket p q
      realizes₀ := by
        have hh := congrArg (simsWeightSubgroup G 1).subtype (X.bracket_realized p q hpq)
        simpa only [x, y, simsOneExcessPair, inverseFirstCommutator, map_commutatorElement,
          map_inv, map_evalPowerWord, Function.comp_def, Subgroup.subtype_apply] using hh
      realizes₁ := by
        have hh := congrArg (simsWeightSubgroup H 1).subtype (Y.bracket_realized p q hpq)
        simpa only [x, y, simsOneExcessPair, inverseFirstCommutator, map_commutatorElement,
          map_inv, map_evalPowerWord, Function.comp_def, Subgroup.subtype_apply] using hh
      below := fun t ht => ⟨X.bracket_weight p q t (by simpa only [hp, hq, m] using ht),
        Y.bracket_weight p q t (by simpa only [hp, hq, m] using ht)⟩
      prefix_eq := fun t ht ht' => P.bracket p q hpq t
        (by simpa only [hp, hq, m] using ht) (by simpa only [hp, hq, m] using ht') }
  let rx := T.restrictMark hm X.actual
  let ry := T.restrictMark hm Y.actual
  let r := (row.extendExcess hcurrent).restrict T.label.toEmbedding
    (fun t => (rx t : G)) (fun t => (ry t : H)) (fun _ => rfl) (fun _ => rfl)
    (fun t ht => lt_of_not_ge fun ht' => ht ((T.mem_range_label t).mpr ht'))
  have hkillG (t : Fin T.length) (ht : c ≤ layout.weight (T.label t)) :
      simsWeightProjection G c (rx t : G) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (simsWeightSubgroup_antitone ht
      (T.restrictMark_weight hm X.actual t))
  have hkillH (t : Fin T.length) (ht : c ≤ layout.weight (T.label t)) :
      simsWeightProjection H c (ry t : H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (simsWeightSubgroup_antitone ht
      (T.restrictMark_weight hm Y.actual t))
  have hw := r.projected (simsWeightProjection G c) (simsWeightProjection H c)
    (show c ≤ m + (ξ + 1) by dsimp [c]; omega) hkillG hkillH
  have hz : (z : G × H) ∈ simsWeightMatchedAtCut E :=
    simsWeightMatchedAtCut_mem_of_commonWord E rx ry (hmarks m hm) hzlow.1 hzlow.2
      (r.cutWord c) hw.1 hw.2
  rw [S.operation_read hi hj _ _ x y hx hy rfl rfl]
  change Additive.ofMul (χ (simsFilteredCommutator S.anti S.bracket hi hj le_rfl x y)) = 0
  rw [← simsFilteredChar_inverseFirst S.anti S.bracket hi hj χ (S.kills_next m hm) x y]
  exact congrArg Additive.ofMul ((S.cut m hm).read_high hm z hz)

end Erdos1160.Higman
