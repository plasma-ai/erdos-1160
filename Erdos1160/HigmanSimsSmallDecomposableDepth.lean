module

public import Erdos1160.HigmanSimsDecomposableNumerics

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.BigOperators.Ring.Finset

meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.NormNum

/-!
# The effective count for shallow decomposable Sims profiles
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The second layer is binary and the later ordinary layers have total height
at most three. -/
abbrev SimsSmallDepthProfile (m d : ℕ) :=
  {P : SimsOuterProfile m d m // (∀ j, P.radixExponent 2 j = 1) ∧
    (∑ i ∈ Finset.Icc 3 m, P.height i) ≤ 3}

/-- A group in this family has a shallow profile whose leading table has all
but at most one independent scalar form decomposable. -/
def HasSimsSmallDecomposableDepth (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : Fin (m + 1)) (P : SimsSmallDepthProfile m d.val) (W : P.val.Witness G),
    HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (P.val.layout.layerSize 2 - 1)

/-- A hyperplane whose restricted bracket spans at most one dimension gives
the decomposable-table condition for a shallow profile. -/
theorem hasSimsSmallDecomposableDepth_of_hyperplane {m d : ℕ} {G : FiniteGrp.{0}}
    [Group.IsNilpotent G] (hd : d ≤ m)
    (P : SimsSmallDepthProfile m d) (W : P.val.Witness G) (D : SimsOuterProfile.Witness.BinaryLeadingData W)
    (α : Module.Dual 𝔽₂ (SimsBinaryLayer P.val 1)) (z : SimsBinaryLayer P.val 1) (hz : α z = 1)
    (U : Submodule 𝔽₂ (SimsBinaryLayer P.val 2)) (hUdim : Module.finrank 𝔽₂ U ≤ 1)
    (hU : ∀ x y, α x = 0 → α y = 0 → D.pairing x y ∈ U) :
    HasSimsSmallDecomposableDepth m G := by
  refine ⟨⟨d, Nat.lt_succ_of_le hd⟩, P, W, ?_⟩
  exact (D.hasDecomposableFirstTable_of_hyperplane α z hz U hU).mono (Nat.sub_le_sub_left hUdim _)

/-- The profile, power, and bracket alphabets bound the full family, with all
choices of rank included. -/
theorem gWith_simsSmallDecomposableDepth_le {m : ℕ} (hm : 3 ≤ m) :
    gWith (HasSimsSmallDecomposableDepth m) (2 ^ m) ≤ 2 ^ (7 * m ^ 2 + 24 * m) := by
  classical
  let I := Σ d : Fin (m + 1), SimsSmallDepthProfile m d.val
  let : Fintype I := Fintype.ofFinite _
  let F (p : I) (G : FiniteGrp.{0}) := ∃ W : p.2.val.Witness G,
    HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (p.2.val.layout.layerSize 2 - 1)
  have hcount (p : I) : gWith (F p) (2 ^ m) ≤ 2 ^ (m ^ 2 + (4 * m ^ 2 + 18 * m)) := by
    let P := p.2.val
    let q := P.layout.layerSize 2 - 1
    have hc : 2 ≤ m := by omega
    exact (gWith_simsDecomposableOuterProfile_le P q _ p.2.property.1
      (fun _ _ W _ => SimsOuterProfile.Witness.decomposableBracketExponent_le_quad P W hc p.2.property.2)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right P.powerArrayExponent_le_sq _))
  have hcard : Nat.card I ≤ (m + 1) * 2 ^ (2 * m ^ 2 + 5 * m) := by
    change Nat.card (Σ d : Fin (m + 1), SimsSmallDepthProfile m d.val) ≤ _
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _d : Fin (m + 1), 2 ^ (2 * m ^ 2 + 5 * m) := by
        apply Finset.sum_le_sum
        intro d _
        exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
          (card_simsOuterProfile_le_quad hm (Nat.le_of_lt_succ d.isLt))
      _ = _ := by simp
  calc
    _ ≤ ∑ p : I, gWith (F p) (2 ^ m) := by
      apply gWith_le_sum_of_order_cover
      rintro G _ ⟨d, P, W, hW⟩
      exact ⟨⟨d, P⟩, W, hW⟩
    _ ≤ ∑ _p : I, 2 ^ (m ^ 2 + (4 * m ^ 2 + 18 * m)) := Finset.sum_le_sum fun p _ => hcount p
    _ = Nat.card I * 2 ^ (m ^ 2 + (4 * m ^ 2 + 18 * m)) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ((m + 1) * 2 ^ (2 * m ^ 2 + 5 * m)) * 2 ^ (m ^ 2 + (4 * m ^ 2 + 18 * m)) :=
      Nat.mul_le_mul_right _ hcard
    _ ≤ (2 ^ m * 2 ^ (2 * m ^ 2 + 5 * m)) * 2 ^ (m ^ 2 + (4 * m ^ 2 + 18 * m)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := m)))
    _ = _ := by simp only [← pow_add]; congr 1; omega

/-- The shallow decomposable family fits one effective Higman allowance from
exponent 104. -/
theorem gWith_simsSmallDecomposableDepth_le_higman {m : ℕ} (hm : 104 ≤ m) :
    (gWith (HasSimsSmallDecomposableDepth m) (2 ^ m) : ℝ) ≤
      2 ^ (higmanExponent (m + 1) - m) := by
  have h : (gWith (HasSimsSmallDecomposableDepth m) (2 ^ m) : ℝ) ≤ 2 ^ (7 * m ^ 2 + 24 * m : ℕ) := by
    exact_mod_cast gWith_simsSmallDecomposableDepth_le (m := m) (by omega)
  exact h.trans (simsDecomposableBudget_le_higman hm)

/-- A bound on the complement of the shallow decomposable family extends
to the entire family with one additional Higman allowance. -/
theorem gWith_le_higman_of_smallDecomposableDepth_complement {m C : ℕ}
    (family : FiniteGrp.{0} → Prop) (hm : 104 ≤ m)
    (hrest : (gWith (fun G => family G ∧ ¬ HasSimsSmallDecomposableDepth m G) (2 ^ m) : ℝ) ≤
      C * 2 ^ (higmanExponent (m + 1) - m)) :
    (gWith family (2 ^ m) : ℝ) ≤ (C + 1 : ℕ) * 2 ^ (higmanExponent (m + 1) - m) := by
  let Q : Fin 2 → FiniteGrp.{0} → Prop :=
    ![HasSimsSmallDecomposableDepth m, fun G => family G ∧ ¬ HasSimsSmallDecomposableDepth m G]
  have hcover : gWith family (2 ^ m) ≤
      gWith (HasSimsSmallDecomposableDepth m) (2 ^ m) +
        gWith (fun G => family G ∧ ¬ HasSimsSmallDecomposableDepth m G) (2 ^ m) := by
    classical
    have hs := gWith_le_sum_of_order_cover Q (P := family) (n := 2 ^ m) (by
      intro G _ hG
      by_cases h : HasSimsSmallDecomposableDepth m G
      · exact ⟨0, h⟩
      · exact ⟨1, hG, h⟩)
    simpa [Q, Fin.sum_univ_two] using hs
  calc
    _ ≤ (gWith (HasSimsSmallDecomposableDepth m) (2 ^ m) : ℝ) +
        (gWith (fun G => family G ∧ ¬ HasSimsSmallDecomposableDepth m G) (2 ^ m) : ℝ) := by
      exact_mod_cast hcover
    _ ≤ 2 ^ (higmanExponent (m + 1) - m) + C * 2 ^ (higmanExponent (m + 1) - m) :=
      add_le_add (gWith_simsSmallDecomposableDepth_le_higman hm) hrest
    _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

end Erdos1160.Higman
