module

public import Erdos1160.HigmanSimsActualHighSplitRead
public import Erdos1160.HigmanSimsAdditiveRightSplitRead

meta import Lean.Elab.Tactic.Omega

/-!
# Reading the high leg in the homogeneous Sims cocycle identity
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H]
variable {F : ℕ → Subgroup (G × H)} {i j k m ξ : ℕ}

/-- The actual high leg is the defect of the ordinary leading bracket
against the outer input, expressed in the weight of the outer read. -/
theorem simsSplit_high_homogeneous (hF : Antitone F)
    (hb : ∀ a b, 0 < a → 0 < b → ⁅F a, F b⁆ ≤ F (a + b))
    (T : SimsSplitReadCut (F (i + j)) (i + j) ξ) (U : SimsSplitReadCut (F m) m ξ)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hm : 0 < m)
    (hdeg : m = i + j + k) (hξ : 0 < ξ)
    (x : F i) (y : F j) (z : F k)
    (hx : (x : G × H).2 ∈ simsWeightSubgroup H i)
    (hy : (y : G × H).2 ∈ simsWeightSubgroup H j)
    (s : SimsHighRightSplit (simsFilteredCommutator hF hb hi hj le_rfl x y) T.high)
    (u : SimsReadAddLayer H i) (v : SimsReadAddLayer H j) (w : SimsReadAddLayer H k)
    (hu : (u.toMul : H ⧸ simsWeightSubgroup H (i + 1)) = simsWeightProjection H (i + 1) (x : G × H).2)
    (hv : (v.toMul : H ⧸ simsWeightSubgroup H (j + 1)) = simsWeightProjection H (j + 1) (y : G × H).2)
    (lift : SimsReadAddLayer H (i + j) → F (i + j))
    (hlift : ∀ a, (lift a : G × H) ∈ simsWeightMatchedAtCut T.high)
    (hproj : ∀ a, simsWeightProjection H (i + j + 1) (lift a : G × H).2 = (a.toMul : H ⧸ _))
    (N : simsWeightStrip G (i + j + 1) (i + j + ξ + 1) ≃*
      simsWeightStrip H (i + j + 1) (i + j + ξ + 1))
    (hN : simsWeightMatchedAtCut N ≤ F (i + j + 1))
    (hdiag : let step := Nat.le_succ (i + j)
      let same : i + j + ξ + 1 ≤ i + j + ξ + 1 := le_rfl
      T.high.toMonoidHom.comp (simsWeightStripTruncate G step same) =
        (simsWeightStripTruncate H step same).comp N.toMonoidHom)
    (hnext : F (m + 1) ≤ simsWeightMatchedAtCut U.high)
    (hχ : ∀ a : F m, (a : G × H) ∈ F (m + 1) → U.read hm a = 1)
    (D : SimsHomogeneousOperation (SimsReadAddLayer H) ξ)
    (hD : ∀ a : SimsReadAddLayer H (i + j),
      Additive.ofMul (simsFilteredCharLeft hF hb (Nat.add_pos_left hi j) hk hm hdeg.le
        (U.read hm) hχ z (lift a)) =
      simsHomogeneousCast (SimsReadAddLayer H) (congrArg (· + ξ) hdeg.symm) (D (i + j) k a w)) :
    Additive.ofMul (simsFilteredCharLeft hF hb (Nat.add_pos_left hi j) hk hm hdeg.le
      (U.read hm) hχ z s.high) =
      simsHomogeneousCast (SimsReadAddLayer H) (congrArg (· + ξ) hdeg.symm)
        (D (i + j) k (simsRightHomogeneousBracket H i j u v) w) := by
  have hr := simsSplit_high_read hF hb T U hi hj hk hm hdeg hξ x y z hx hy s
    (fun a => lift (Additive.ofMul a)) (fun a => hlift (Additive.ofMul a))
    (fun a => hproj (Additive.ofMul a)) N hN hdiag hnext
  dsimp only at hr
  have hu' : simsWeightStripMap H i (i + 1) ⟨(x : G × H).2, hx⟩ = u.toMul :=
    Subtype.ext hu.symm
  have hv' : simsWeightStripMap H j (j + 1) ⟨(y : G × H).2, hy⟩ = v.toMul :=
    Subtype.ext hv.symm
  rw [hu', hv'] at hr
  have hb' : simsRightHomogeneousBracket H i j u v =
      Additive.ofMul (simsConsecutiveBracket hi hj (rfl : i + j = i + j) u.toMul v.toMul) :=
    simsRightHomogeneousBracket_cast hi hj rfl u v
  have he : Additive.ofMul (simsFilteredCharLeft hF hb (Nat.add_pos_left hi j) hk hm hdeg.le
      (U.read hm) hχ z s.high) =
      Additive.ofMul (simsFilteredCharLeft hF hb (Nat.add_pos_left hi j) hk hm hdeg.le
        (U.read hm) hχ z (lift (simsRightHomogeneousBracket H i j u v))) := by
    rw [hb']
    exact congrArg Additive.ofMul hr
  exact he.trans (hD _)

end Erdos1160.Higman
