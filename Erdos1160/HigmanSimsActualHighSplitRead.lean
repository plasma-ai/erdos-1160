module

public import Erdos1160.HigmanSimsRightHighRepresentatives

meta import Lean.Elab.Tactic.Omega

/-!
# The high bracket leg in the actual Sims defect comparison
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]
variable {F : ℕ → Subgroup (G × H)} {i j k m ξ : ℕ}

/-- The ordinary leading class of the split high part is the ordinary
bracket of the original right leading inputs. -/
theorem simsSplit_high_bracketLeading (hF : Antitone F)
    (hb : ∀ a b, 0 < a → 0 < b → ⁅F a, F b⁆ ≤ F (a + b))
    (T : SimsSplitReadCut (F (i + j)) (i + j) ξ)
    (hi : 0 < i) (hj : 0 < j) (hξ : 0 < ξ) (x : F i) (y : F j)
    (hx : (x : G × H).2 ∈ simsWeightSubgroup H i)
    (hy : (y : G × H).2 ∈ simsWeightSubgroup H j)
    (s : SimsHighRightSplit (simsFilteredCommutator hF hb hi hj le_rfl x y) T.high) :
    simsWeightProjection H (i + j + 1) (s.high : G × H).2 =
      ((simsConsecutiveBracket hi hj (rfl : i + j = i + j)
        (simsWeightStripMap H i (i + 1) ⟨(x : G × H).2, hx⟩)
        (simsWeightStripMap H j (j + 1) ⟨(y : G × H).2, hy⟩) :
          SimsReadLayer H (i + j)) : H ⧸ simsWeightSubgroup H (i + j + 1)) := by
  refine (simsSplit_high_rightLeading hξ T _ s).trans ?_
  exact (simsConsecutiveBracket_read hi hj rfl _ _
    ⟨(x : G × H).2, hx⟩ ⟨(y : G × H).2, hy⟩ rfl rfl).symm

/-- Replacing the high part by the high lift of its ordinary bracket
class preserves the outer defect. -/
theorem simsSplit_high_read (hF : Antitone F)
    (hb : ∀ a b, 0 < a → 0 < b → ⁅F a, F b⁆ ≤ F (a + b))
    (T : SimsSplitReadCut (F (i + j)) (i + j) ξ) (U : SimsSplitReadCut (F m) m ξ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hm : 0 < m)
    (hdeg : m = i + j + k) (hξ : 0 < ξ)
    (x : F i) (y : F j) (z : F k)
    (hx : (x : G × H).2 ∈ simsWeightSubgroup H i)
    (hy : (y : G × H).2 ∈ simsWeightSubgroup H j)
    (s : SimsHighRightSplit (simsFilteredCommutator hF hb hi hj le_rfl x y) T.high)
    (lift : SimsReadLayer H (i + j) → F (i + j))
    (hlift : ∀ a, (lift a : G × H) ∈ simsWeightMatchedAtCut T.high)
    (hproj : ∀ a, simsWeightProjection H (i + j + 1) (lift a : G × H).2 = (a : H ⧸ _))
    (N : simsWeightStrip G (i + j + 1) (i + j + ξ + 1) ≃*
      simsWeightStrip H (i + j + 1) (i + j + ξ + 1))
    (hN : simsWeightMatchedAtCut N ≤ F (i + j + 1))
    (hdiag : let step := Nat.le_succ (i + j)
      let same : i + j + ξ + 1 ≤ i + j + ξ + 1 := le_rfl
      T.high.toMonoidHom.comp (simsWeightStripTruncate G step same) =
        (simsWeightStripTruncate H step same).comp N.toMonoidHom)
    (hnext : F (m + 1) ≤ simsWeightMatchedAtCut U.high) :
    let a := simsConsecutiveBracket hi hj (rfl : i + j = i + j)
      (simsWeightStripMap H i (i + 1) ⟨(x : G × H).2, hx⟩)
      (simsWeightStripMap H j (j + 1) ⟨(y : G × H).2, hy⟩)
    U.read hm (simsFilteredCommutator hF hb (Nat.add_pos_left hi j) hk hdeg.le s.high z) =
      U.read hm (simsFilteredCommutator hF hb (Nat.add_pos_left hi j) hk hdeg.le (lift a) z) := by
  subst m
  dsimp only
  let a := simsConsecutiveBracket hi hj (rfl : i + j = i + j)
    (simsWeightStripMap H i (i + 1) ⟨(x : G × H).2, hx⟩)
    (simsWeightStripMap H j (j + 1) ⟨(y : G × H).2, hy⟩)
  have hproj' : simsWeightProjection H (i + j + 1) (s.high : G × H).2 =
      simsWeightProjection H (i + j + 1) (lift a : G × H).2 :=
    (simsSplit_high_bracketLeading hF hb T hi hj hξ x y hx hy s).trans (hproj a).symm
  have hquot : (s.high : G × H) / (lift a : G × H) ∈ F (i + j + 1) :=
    hN (simsMatched_high_div_mem_next_of_right (by omega) T.high N hdiag
      ⟨(s.high : G × H), s.high_mem⟩ ⟨(lift a : G × H), hlift a⟩ hproj')
  have hkill (v : F (i + j + k)) (hv : (v : G × H) ∈ F (i + j + k + 1)) : U.read hm v = 1 :=
    U.read_high hm v (hnext hv)
  have hz : (z : G × H) / (z : G × H) ∈ F (k + 1) := by
    rw [div_self']
    exact one_mem _
  let _ := simsReadLayerCommGroup H (i + j + k + ξ)
  exact simsFilteredChar_bracket_congr hF hb (Nat.add_pos_left hi j) hk (U.read hm) hkill
    s.high (lift a) z z hquot hz

end Erdos1160.Higman
