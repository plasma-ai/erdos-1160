module

public import Erdos1160.HigmanSimsAdditiveRightSplitRead
public import Erdos1160.HigmanSimsActualWeightChart

/-!
# Ordinary homogeneous generation from the actual Sims marks
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

variable {H : Type*} [Group H] {n : ℕ} {layout : SimsWeightChartLayout n 1}

namespace SimsActualWeightChart

/-- Read an actual mark in an ordinary homogeneous factor. -/
def homogeneousMark (Y : SimsActualWeightChart H layout) (i : ℕ) (p : Fin n)
    (hp : i ≤ layout.weight p) : SimsReadAddLayer H i :=
  Additive.ofMul (simsWeightStripMap H i (i + 1)
    ⟨(Y.mark p : H), simsWeightSubgroup_antitone hp (Y.mark_weight p)⟩)

/-- The ordered marks of one actual layer generate its full additive factor. -/
theorem homogeneousMarks_generate (Y : SimsActualWeightChart H layout) (i : ℕ) (hi : 0 < i) :
    AddSubgroup.closure (Set.range fun p : Fin (layout.layerSize i) =>
      Y.homogeneousMark i (layout.locate i p) (layout.locate_weight i p).ge) = ⊤ := by
  change AddSubgroup.closure (Additive.toMul ⁻¹'
    Set.range (simsWeightChartProjectedMarks layout Y.mark Y.mark_weight i)) = ⊤
  rw [← Subgroup.toAddSubgroup_closure, Y.layer_generates i hi]
  rfl

end SimsActualWeightChart

/-- Read the raw commutator of actual lifts using the ordinary biadditive operation. -/
theorem simsRightHomogeneousBracket_actual {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (x : simsWeightSubgroup H i) (y : simsWeightSubgroup H j) :
    simsRightHomogeneousBracket H i j
      (Additive.ofMul (simsWeightStripMap H i (i + 1) x))
      (Additive.ofMul (simsWeightStripMap H j (j + 1) y)) =
    Additive.ofMul (simsWeightStripMap H (i + j) (i + j + 1)
      ⟨⁅(x : H), (y : H)⁆, simsWeightCommutator_mem hi hj le_rfl x.property y.property⟩) := by
  let u := simsWeightStripMap H i (i + 1) x
  let v := simsWeightStripMap H j (j + 1) y
  have h : simsRightHomogeneousBracket H i j (Additive.ofMul u) (Additive.ofMul v) =
      Additive.ofMul (simsConsecutiveBracket hi hj (rfl : i + j = i + j) u v) :=
    simsRightHomogeneousBracket_cast hi hj rfl (Additive.ofMul u) (Additive.ofMul v)
  rw [h]
  apply congrArg Additive.ofMul
  exact Subtype.ext (simsConsecutiveBracket_read hi hj rfl u v x y rfl rfl)

/-- Reading two inverses in the ordinary factor gives the same bracket.
Thus the exact stored inverse-first defining marks give the ordinary bracket. -/
theorem simsRightHomogeneousBracket_actual_inverseFirst {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (x : simsWeightSubgroup H i) (y : simsWeightSubgroup H j) :
    simsRightHomogeneousBracket H i j
      (Additive.ofMul (simsWeightStripMap H i (i + 1) x))
      (Additive.ofMul (simsWeightStripMap H j (j + 1) y)) =
    Additive.ofMul (simsWeightStripMap H (i + j) (i + j + 1)
      ⟨inverseFirstCommutator (x : H) (y : H),
        simsWeightCommutator_mem hi hj le_rfl (inv_mem x.property) (inv_mem y.property)⟩) := by
  change _ = Additive.ofMul (simsWeightStripMap H (i + j) (i + j + 1)
    ⟨⁅(↑(x⁻¹) : H), (↑(y⁻¹) : H)⁆,
      simsWeightCommutator_mem hi hj le_rfl (x⁻¹).property (y⁻¹).property⟩)
  rw [← simsRightHomogeneousBracket_actual hi hj x⁻¹ y⁻¹]
  rw [map_inv (simsWeightStripMap H i (i + 1)), map_inv (simsWeightStripMap H j (j + 1))]
  let u : SimsReadAddLayer H i := Additive.ofMul (simsWeightStripMap H i (i + 1) x)
  let v : SimsReadAddLayer H j := Additive.ofMul (simsWeightStripMap H j (j + 1) y)
  change simsRightHomogeneousBracket H i j u v = simsRightHomogeneousBracket H i j (-u) (-v)
  rw [map_neg (simsRightHomogeneousBracket H i j), AddMonoidHom.neg_apply,
    map_neg (simsRightHomogeneousBracket H i j u), neg_neg]

/-- Actual defining pairs of the second layer and of each successor
supply the two ordinary generation facts for homogeneous propagation. -/
theorem SimsActualWeightChart.coreBracket_generates (Y : SimsActualWeightChart H layout)
    (core : Set (SimsReadAddLayer H 1))
    (h₂ : ∀ p : Fin (layout.layerSize 2), ∃ x ∈ core, ∃ y ∈ core,
      simsRightHomogeneousBracket H 1 1 x y =
        Y.homogeneousMark 2 (layout.locate 2 p) (layout.locate_weight 2 p).ge)
    (hstep : ∀ i, 2 ≤ i → ∀ p : Fin (layout.layerSize (i + 1)),
      ∃ (x : SimsReadAddLayer H i), ∃ y ∈ core,
        simsRightHomogeneousBracket H i 1 x y =
          Y.homogeneousMark (i + 1) (layout.locate (i + 1) p) (layout.locate_weight (i + 1) p).ge) :
    AddSubgroup.closure {z : SimsReadAddLayer H 2 |
      ∃ x ∈ core, ∃ y ∈ core, simsRightHomogeneousBracket H 1 1 x y = z} = ⊤ ∧
    ∀ i, 2 ≤ i → AddSubgroup.closure {z : SimsReadAddLayer H (i + 1) |
      ∃ (x : SimsReadAddLayer H i), ∃ y ∈ core, simsRightHomogeneousBracket H i 1 x y = z} = ⊤ := by
  constructor
  · apply eq_top_iff.mpr
    rw [← Y.homogeneousMarks_generate 2 (by decide)]
    apply AddSubgroup.closure_mono
    rintro _ ⟨p, rfl⟩
    exact h₂ p
  · intro i hi
    apply eq_top_iff.mpr
    rw [← Y.homogeneousMarks_generate (i + 1) (Nat.succ_pos i)]
    apply AddSubgroup.closure_mono
    rintro _ ⟨p, rfl⟩
    exact hstep i hi p

end Erdos1160.Higman
