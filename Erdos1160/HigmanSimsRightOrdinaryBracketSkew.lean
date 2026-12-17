module

public import Erdos1160.HigmanSimsAdditiveRightSplitRead

/-!
# Skew-symmetry of the ordinary bracket in right leading coordinates
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

/-- Ordinary group commutator inversion gives skew-symmetry on the
additive consecutive factors. -/
theorem simsRightHomogeneousBracket_skew (H : Type*) [Group H] :
    SimsHomogeneousSkew (simsRightHomogeneousBracket H) := by
  intro i j x y
  by_cases hi : 0 < i
  · by_cases hj : 0 < j
    · rw [simsRightHomogeneousBracket_cast hj hi (Nat.add_comm i j) y x]
      have hleft : simsRightHomogeneousBracket H i j x y =
          Additive.ofMul (simsConsecutiveBracket hi hj (rfl : i + j = i + j) x.toMul y.toMul) :=
        simsRightHomogeneousBracket_cast hi hj rfl x y
      rw [hleft]
      change Additive.ofMul (simsConsecutiveBracket hi hj (rfl : i + j = i + j) x.toMul y.toMul) =
        Additive.ofMul ((simsConsecutiveBracket hj hi (Nat.add_comm i j) y.toMul x.toMul)⁻¹)
      apply congrArg Additive.ofMul
      apply Subtype.ext
      change (simsConsecutiveBracket hi hj (rfl : i + j = i + j) x.toMul y.toMul :
          H ⧸ simsWeightSubgroup H (i + j + 1)) =
        ((simsConsecutiveBracket hj hi (Nat.add_comm i j) y.toMul x.toMul :
          SimsReadLayer H (i + j)) : H ⧸ simsWeightSubgroup H (i + j + 1))⁻¹
      rw [simsConsecutiveBracket_read hi hj rfl x.toMul y.toMul
        (simsReadLayerLift x.toMul) (simsReadLayerLift y.toMul)
        (simsReadLayerLift_spec x.toMul) (simsReadLayerLift_spec y.toMul)]
      rw [simsConsecutiveBracket_read hj hi (Nat.add_comm i j) y.toMul x.toMul
        (simsReadLayerLift y.toMul) (simsReadLayerLift x.toMul)
        (simsReadLayerLift_spec y.toMul) (simsReadLayerLift_spec x.toMul)]
      rw [← map_inv, commutatorElement_inv]
    · simp [simsRightHomogeneousBracket, hi, hj]
  · simp [simsRightHomogeneousBracket, hi]

end Erdos1160.Higman
