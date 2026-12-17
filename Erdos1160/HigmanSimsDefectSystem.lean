module

public import Erdos1160.HigmanSimsAdditiveRightSplitRead
public import Erdos1160.HigmanSimsGradedDefectComparisons

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

/-- The low and high cuts and their adjacent-degree square are chosen once per degree. -/
structure SimsDefectSystem (G H : Type*) [Group G] [Group H] (ξ : ℕ) where
  F : ℕ → Subgroup (G × H)
  anti : Antitone F
  bracket : ∀ i j, 0 < i → 0 < j → ⁅F i, F j⁆ ≤ F (i + j)
  cut : ∀ i, 0 < i → SimsSplitReadCut (F i) i ξ
  low_eq : ∀ i hi, F i = simsWeightMatchedPairs (cut i hi).low
  high_le : ∀ i hi, simsWeightMatchedAtCut (cut i hi).high ≤ F i
  next : ∀ i, 0 < i → simsWeightStrip G (i + 1) (i + ξ + 1) ≃* simsWeightStrip H (i + 1) (i + ξ + 1)
  next_eq : ∀ i hi, F (i + 1) = simsWeightMatchedAtCut (next i hi)
  square : ∀ i hi,
    (cut i hi).high.toMonoidHom.comp (simsWeightStripTruncate G (Nat.le_succ i) (le_rfl : i + ξ + 1 ≤ i + ξ + 1)) =
      (simsWeightStripTruncate H (Nat.le_succ i) (le_rfl : i + ξ + 1 ≤ i + ξ + 1)).comp (next i hi).toMonoidHom

namespace SimsDefectSystem

variable {G H : Type*} [Group G] [Group H] {ξ : ℕ} (S : SimsDefectSystem G H ξ)

theorem next_high (i : ℕ) (hi : 0 < i) : S.F (i + 1) ≤ simsWeightMatchedAtCut (S.cut i hi).high := by
  rw [S.next_eq i hi]
  exact simsMatched_le_of_diagram (Nat.le_succ i) le_rfl _ _ (S.square i hi)

theorem kills_next (i : ℕ) (hi : 0 < i) (w : S.F i) (hw : (w : G × H) ∈ S.F (i + 1)) :
    (S.cut i hi).read hi w = 1 :=
  simsSplitRead_kills_next (S.cut i hi) hi (S.next_high i hi) w hw

noncomputable def lift (i : ℕ) (hi : 0 < i) (x : SimsReadAddLayer H i) : S.F i :=
  (exists_simsRightHighRepresentative (S.cut i hi) (S.high_le i hi) x.toMul).choose

theorem lift_high (i : ℕ) (hi : 0 < i) (x : SimsReadAddLayer H i) :
    (S.lift i hi x : G × H) ∈ simsWeightMatchedAtCut (S.cut i hi).high :=
  (exists_simsRightHighRepresentative (S.cut i hi) (S.high_le i hi) x.toMul).choose_spec.1

theorem lift_proj (i : ℕ) (hi : 0 < i) (x : SimsReadAddLayer H i) :
    simsWeightProjection H (i + 1) (S.lift i hi x : G × H).2 = (x.toMul : H ⧸ _) :=
  (exists_simsRightHighRepresentative (S.cut i hi) (S.high_le i hi) x.toMul).choose_spec.2

theorem high_div_next {i : ℕ} (hi : 0 < i) (u v : S.F i)
    (hu : (u : G × H) ∈ simsWeightMatchedAtCut (S.cut i hi).high)
    (hv : (v : G × H) ∈ simsWeightMatchedAtCut (S.cut i hi).high)
    (huv : simsWeightProjection H (i + 1) (u : G × H).2 = simsWeightProjection H (i + 1) (v : G × H).2) :
    (u : G × H) / (v : G × H) ∈ S.F (i + 1) := by
  rw [S.next_eq i hi]
  exact simsMatched_high_div_mem_next_of_right (by omega) (S.cut i hi).high (S.next i hi)
    (S.square i hi) ⟨u, hu⟩ ⟨v, hv⟩ huv

/-- Read any pair of low representatives in their common output degree. -/
noncomputable def bracketRead {i j m : ℕ} (hi : 0 < i) (hj : 0 < j) (hm : 0 < m) (he : m = i + j)
    (v : S.F i) (w : S.F j) : SimsReadLayer H (m + ξ) :=
  (S.cut m hm).read hm (simsFilteredCommutator S.anti S.bracket hi hj he.le v w)

theorem bracketRead_congr {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (v v' : S.F i) (w w' : S.F j)
    (hv : (v : G × H) ∈ simsWeightMatchedAtCut (S.cut i hi).high)
    (hv' : (v' : G × H) ∈ simsWeightMatchedAtCut (S.cut i hi).high)
    (hw : (w : G × H) ∈ simsWeightMatchedAtCut (S.cut j hj).high)
    (hw' : (w' : G × H) ∈ simsWeightMatchedAtCut (S.cut j hj).high)
    (hl : simsWeightProjection H (i + 1) (v : G × H).2 = simsWeightProjection H (i + 1) (v' : G × H).2)
    (hr : simsWeightProjection H (j + 1) (w : G × H).2 = simsWeightProjection H (j + 1) (w' : G × H).2) :
    S.bracketRead hi hj (Nat.add_pos_left hi j) rfl v w = S.bracketRead hi hj (Nat.add_pos_left hi j) rfl v' w' :=
  simsFilteredChar_bracket_congr S.anti S.bracket hi hj ((S.cut (i + j) (Nat.add_pos_left hi j)).read _)
    (S.kills_next (i + j) _)
    v v' w w' (S.high_div_next hi v v' hv hv' hl) (S.high_div_next hj w w' hw hw' hr)

end SimsDefectSystem

end Erdos1160.Higman
