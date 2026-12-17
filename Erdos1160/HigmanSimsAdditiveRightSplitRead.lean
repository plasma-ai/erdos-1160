module

public import Erdos1160.HigmanSimsRightHighRepresentatives
public import Erdos1160.HigmanSimsHomogeneousPropagation

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

attribute [local instance] simsReadLayerCommGroup

abbrev SimsReadAddLayer (H : Type*) [Group H] (i : ℕ) := Additive (SimsReadLayer H i)

private theorem simsReadLayer_kills_next {i : ℕ} (v : simsWeightSubgroup H i)
    (hv : (v : H) ∈ simsWeightSubgroup H (i + 1)) : simsWeightStripMap H i (i + 1) v = 1 :=
  Subtype.ext ((QuotientGroup.eq_one_iff _).mpr hv)

/-- The bracket on consecutive factors preserves multiplication in each variable. -/
theorem simsConsecutiveBracket_mul {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (∀ (x x' : SimsReadLayer H i) (y : SimsReadLayer H j),
      simsConsecutiveBracket hi hj rfl (x * x') y =
        simsConsecutiveBracket hi hj rfl x y * simsConsecutiveBracket hi hj rfl x' y) ∧
    (∀ (x : SimsReadLayer H i) (y y' : SimsReadLayer H j),
      simsConsecutiveBracket hi hj rfl x (y * y') =
        simsConsecutiveBracket hi hj rfl x y * simsConsecutiveBracket hi hj rfl x y') := by
  let F := simsWeightSubgroup H
  let f := simsWeightStripMap H (i + j) (i + j + 1)
  have hb (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : ⁅F a, F b⁆ ≤ F (a + b) :=
    simsWeightSubgroup_commutator_le ha hb
  have hm : 0 < i + j := Nat.add_pos_left hi j
  let c (x : F i) (y : F j) := simsFilteredCommutator simsWeightSubgroup_antitone hb hi hj le_rfl x y
  have hr (x : F i) (y : F j) :
      simsConsecutiveBracket hi hj rfl (simsWeightStripMap H i (i + 1) x) (simsWeightStripMap H j (j + 1) y) =
        f (c x y) := Subtype.ext (simsConsecutiveBracket_read hi hj rfl _ _ x y rfl rfl)
  constructor
  · intro x x' y
    obtain ⟨t, rfl⟩ := simsWeightStripMap_surjective H i (i + 1) x
    obtain ⟨t', rfl⟩ := simsWeightStripMap_surjective H i (i + 1) x'
    obtain ⟨z, rfl⟩ := simsWeightStripMap_surjective H j (j + 1) y
    rw [← map_mul, hr, hr, hr]
    exact map_mul (simsFilteredCharLeft simsWeightSubgroup_antitone hb hi hj hm le_rfl f
      simsReadLayer_kills_next z) t t'
  · intro x y y'
    obtain ⟨t, rfl⟩ := simsWeightStripMap_surjective H i (i + 1) x
    obtain ⟨z, rfl⟩ := simsWeightStripMap_surjective H j (j + 1) y
    obtain ⟨z', rfl⟩ := simsWeightStripMap_surjective H j (j + 1) y'
    rw [← map_mul, hr, hr, hr]
    let g := simsFilteredCharRight simsWeightSubgroup_antitone hb hi hj hm le_rfl f
      simsReadLayer_kills_next t
    have hg (v : F j) : g v = f (c t v) := simsFilteredCharRight_apply
      simsWeightSubgroup_antitone hb hi hj hm le_rfl f simsReadLayer_kills_next t v
    rw [← hg, ← hg, ← hg, map_mul]

/-- The ordinary integral biadditive operation in right leading coordinates. -/
noncomputable def simsRightHomogeneousBracket (H : Type*) [Group H] :
    SimsHomogeneousOperation (SimsReadAddLayer H) 0 := fun i j =>
  if hi : 0 < i then
    if hj : 0 < j then
      let b (x : SimsReadAddLayer H i) (y : SimsReadAddLayer H j) :=
        Additive.ofMul (simsConsecutiveBracket hi hj rfl x.toMul y.toMul)
      AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (b x) (fun y z =>
        congrArg Additive.ofMul ((simsConsecutiveBracket_mul hi hj).2 x.toMul y.toMul z.toMul)))
        (fun x y => AddMonoidHom.ext fun z =>
          congrArg Additive.ofMul ((simsConsecutiveBracket_mul hi hj).1 x.toMul y.toMul z.toMul))
    else 0
  else 0

/-- Reindex the canonical additive bracket to the output weight of the outer character. -/
theorem simsRightHomogeneousBracket_cast {i j c : ℕ} (hi : 0 < i) (hj : 0 < j) (hc : c = i + j)
    (x : SimsReadAddLayer H i) (y : SimsReadAddLayer H j) :
    simsHomogeneousCast (SimsReadAddLayer H) (by omega : i + j + 0 = c)
      (simsRightHomogeneousBracket H i j x y) =
        Additive.ofMul (simsConsecutiveBracket hi hj hc x.toMul y.toMul) := by
  subst c
  simp [simsHomogeneousCast, simsRightHomogeneousBracket, hi, hj, AddMonoidHom.mk']

variable {F : ℕ → Subgroup (G × H)} {a k m ξ : ℕ}

/-- The right conjunct used in the homogeneous Hall-Witt adapter, with its actual
layer, named character and constructed ordinary bracket. -/
theorem simsSplit_right_homogeneous (T : SimsSplitReadCut (F a) a ξ) (U : SimsSplitReadCut (F m) m ξ)
    (hF : Antitone F) (hb : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j))
    (ha : 0 < a) (hk : 0 < k) (hm : 0 < m) (hdeg : m = a + k)
    (hχ : ∀ u : F m, (u : G × H) ∈ F (m + 1) → U.read hm u = 1)
    (v : F a) (s : SimsHighRightSplit v T.high) (z : F k)
    (hz : (z : G × H).2 ∈ simsWeightSubgroup H k)
    (d : SimsReadAddLayer H (a + ξ)) (w : SimsReadAddLayer H k)
    (hd : d.toMul = T.read ha v)
    (hw : (w.toMul : H ⧸ simsWeightSubgroup H (k + 1)) = simsWeightProjection H (k + 1) (z : G × H).2) :
    Additive.ofMul (simsFilteredCharLeft hF hb ha hk hm hdeg.le (U.read hm) hχ z s.right) =
      simsHomogeneousCast (SimsReadAddLayer H) (by omega : a + ξ + k + 0 = m + ξ)
        (simsRightHomogeneousBracket H (a + ξ) k d w) := by
  rw [simsRightHomogeneousBracket_cast (by omega : 0 < a + ξ) hk (by omega : m + ξ = a + ξ + k)]
  apply congrArg Additive.ofMul
  have hw' : w.toMul = simsWeightStripMap H k (k + 1) ⟨(z : G × H).2, hz⟩ := Subtype.ext hw
  rw [hd, hw']
  exact simsSplit_right_read T U ha hk hm hdeg v s z hz
    (simsFilteredCommutator hF hb ha hk hdeg.le s.right z) rfl

end Erdos1160.Higman
