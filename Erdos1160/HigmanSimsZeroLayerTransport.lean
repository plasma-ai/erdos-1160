module

public import Erdos1160.HigmanSimsReferenceDigits
public import Erdos1160.HigmanSimsOneChartMatchedPair
import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# Marked consecutive layers before the leading brackets are recorded
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H] {n cut : ℕ}
variable {layout : SimsWeightChartLayout n 1} {ord : List (Fin n)}
variable {X : SimsStoredWeightChart G layout ord} {Y : SimsStoredWeightChart H layout ord}

/-- Only the ordered radix blocks and power words enter the prefix at excess zero. -/
theorem SimsStoredChartPrefix.zero_of_blocks_power
    (hblocks : ∀ j, 1 ≤ j → j < cut →
      List.ofFn (X.actual.radixExponent j) = List.ofFn (Y.actual.radixExponent j))
    (hpower : X.power = Y.power) : SimsStoredChartPrefix X Y cut 0 :=
  ⟨hblocks, hpower, fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩

/-- Record one common marked layer and read bounded digits in either chart. -/
theorem SimsStoredChartPrefix.exists_zeroLayerEquiv [Finite G] [Finite H]
    [Group.IsNilpotent G] [Group.IsNilpotent H] (P : SimsStoredChartPrefix X Y cut 0)
    {i : ℕ} (hi : 0 < i) (hcut : i + 1 ≤ cut) :
    ∃ e : SimsReadAddLayer G i ≃+ SimsReadAddLayer H i,
      (∀ p hp, e (X.actual.homogeneousMark i p hp) = Y.actual.homogeneousMark i p hp) ∧
      (∀ l r, e (X.actual.sliceValue i l r) = Y.actual.sliceValue i l r) ∧
      ∀ r t : Fin n → ℕ,
        (∀ p, r (layout.locate i p) < 2 ^ X.actual.radixExponent i p) →
        (∀ p, t (layout.locate i p) < 2 ^ Y.actual.radixExponent i p) →
        (e (X.actual.sliceValue i (List.finRange n) r) = Y.actual.sliceValue i (List.finRange n) t ↔
          ∀ p, r (layout.locate i p) = t (layout.locate i p)) := by
  let T := SimsWeightChartTailLayout.ofCut layout i
  obtain ⟨f, hf⟩ := P.exists_tailComparison T hi (Nat.le_succ i) hcut (by simp)
  let e : SimsReadAddLayer G i ≃+ SimsReadAddLayer H i := MulEquiv.toAdditive f
  have hmark (p : Fin n) (hp : i ≤ layout.weight p) :
      e (X.actual.homogeneousMark i p hp) = Y.actual.homogeneousMark i p hp := by
    obtain ⟨q, rfl⟩ := (T.mem_range_label p).mpr hp
    exact congrArg Additive.ofMul (hf q)
  have hslice (l : List (Fin n)) (r : Fin n → ℕ) :
      e (X.actual.sliceValue i l r) = Y.actual.sliceValue i l r := by
    unfold SimsActualWeightChart.sliceValue
    rw [map_list_sum, List.map_map]
    apply congrArg List.sum
    apply congrArg (fun g => l.map g)
    funext p
    change e (r p • X.actual.sliceMark i p) = _
    rw [map_nsmul]
    by_cases hp : i ≤ layout.weight p
    · simp only [SimsActualWeightChart.sliceMark, dite_eq_left hp, hmark p hp]
    · simp only [SimsActualWeightChart.sliceMark, dite_eq_right hp, map_zero]
  refine ⟨e, hmark, hslice, ?_⟩
  intro r t hr ht
  have hrad := List.ofFn_injective (P.layer_blocks i hi (Nat.lt_of_succ_le hcut))
  rw [hslice]
  exact Y.actual.sliceValue_finRange_eq_iff hi r t (hrad ▸ hr) ht

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsStoredChartPrefix.exists_zeroLayerEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsStoredChartPrefix.exists_zeroLayerEquiv
