module

public import Erdos1160.HigmanSimsAdditiveHighSplitRead
public import Erdos1160.HigmanSimsHomogeneousActualSixTerms

/-!
# Homogeneous Hall-Witt on the normalized right leading factors
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H]
variable {F : ℕ → Subgroup (G × H)} {ξ : ℕ}

/-- The exact high and right reads identify the six actual Hall-Witt
terms with the homogeneous identity of the normalized defect. -/
theorem simsHomogeneousSixTerms_of_rightNormalized (hF : Antitone F)
    (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j))
    (hξ : 0 < ξ)
    (T : ∀ a, 0 < a → SimsSplitReadCut (F a) a ξ)
    (he : ∀ a ha, F a = simsWeightMatchedAtCut (T a ha).low)
    (hE : ∀ a ha, simsWeightMatchedAtCut (T a ha).high ≤ F a)
    (N : ∀ a, 0 < a → simsWeightStrip G (a + 1) (a + ξ + 1) ≃*
      simsWeightStrip H (a + 1) (a + ξ + 1))
    (hN : ∀ a ha, simsWeightMatchedAtCut (N a ha) ≤ F (a + 1))
    (hdiag : ∀ a ha, let step := Nat.le_succ a
      let same : a + ξ + 1 ≤ a + ξ + 1 := le_rfl
      (T a ha).high.toMonoidHom.comp (simsWeightStripTruncate G step same) =
        (simsWeightStripTruncate H step same).comp (N a ha).toMonoidHom)
    (hnext : ∀ a ha, F (a + 1) ≤ simsWeightMatchedAtCut (T a ha).high)
    (lift : ∀ a, 0 < a → SimsReadAddLayer H a → F a)
    (hlift : ∀ a ha x, (lift a ha x : G × H) ∈ simsWeightMatchedAtCut (T a ha).high)
    (hproj : ∀ a ha x, simsWeightProjection H (a + 1) (lift a ha x : G × H).2 =
      (x.toMul : H ⧸ simsWeightSubgroup H (a + 1)))
    (D : SimsHomogeneousOperation (SimsReadAddLayer H) ξ)
    (hD : ∀ (i j : ℕ) (hi : 0 < i) (hj : 0 < j)
      (x : SimsReadAddLayer H i) (y : SimsReadAddLayer H j),
      let hm := Nat.add_pos_left hi j
      Additive.ofMul ((T (i + j) hm).read hm
        (simsFilteredCommutator hF hb hi hj le_rfl (lift i hi x) (lift j hj y))) = D i j x y) :
    SimsHomogeneousSixTerms (simsRightHomogeneousBracket H) D := by
  let e (a : ℕ) (ha : 0 < a) := (T a ha).low
  let E (a : ℕ) (ha : 0 < a) := (T a ha).high
  let χ (a : ℕ) (ha : 0 < a) : F a →* Multiplicative (SimsReadAddLayer H (a + ξ)) := (T a ha).read ha
  have hχ (a : ℕ) (ha : 0 < a) (v : F a) (hv : (v : G × H) ∈ F (a + 1)) :
      χ a ha v = 1 :=
    (T a ha).read_high ha v (hnext a ha hv)
  apply simsHomogeneousSixTerms_of_actual hF hb e E he hE lift χ hχ (simsRightHomogeneousBracket H) D
  intro i j k m hi hj hk hm hdeg x y z s
  subst m
  let a := i + j
  have ha : 0 < a := Nat.add_pos_left hi j
  let v := simsFilteredCommutator hF hb hi hj le_rfl (lift i hi x) (lift j hj y)
  have hright (b : ℕ) (hb' : 0 < b) (u : F b) : (u : G × H).2 ∈ simsWeightSubgroup H b :=
    (mem_simsMatchedPairs.mp ((T b hb').inside u.property)).1.2
  constructor
  · apply simsSplit_high_homogeneous hF hb (T a ha) (T (a + k) hm) hi hj hk hm rfl hξ
      (lift i hi x) (lift j hj y) (lift k hk z) (hright i hi _) (hright j hj _) s x y z
      (hproj i hi x).symm (hproj j hj y).symm (lift a ha) (hlift a ha) (hproj a ha)
      (N a ha) (hN a ha) (hdiag a ha) (hnext (a + k) hm) (hχ (a + k) hm) D
    intro t
    exact hD a k ha hk t z
  · have hd : (D i j x y).toMul = (T a ha).read ha v :=
      (congrArg Additive.toMul (hD i j hi hj x y)).symm
    exact simsSplit_right_homogeneous (T a ha) (T (a + k) hm) hF hb ha hk hm rfl (hχ (a + k) hm)
      v s (lift k hk z) (hright k hk _) (D i j x y) z hd (hproj k hk z).symm

end Erdos1160.Higman
