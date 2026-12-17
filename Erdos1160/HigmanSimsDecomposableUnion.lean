module

public import Erdos1160.HigmanSimsDecomposableProfile
public import Erdos1160.HigmanSimsProfileUnion

import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.BigOperators.Ring.Finset

meta import Lean.Elab.Tactic.Omega

/-!
# Summing the decomposable leading-table count over realized profiles
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ}

/-- A subfamily of independent wedge rows gives the smaller count parameter. -/
theorem HasSimsDecomposableLeadingSpan.mono {k l q q' : ℕ} {A : SimsLeadingMatrix k l}
    (h : HasSimsDecomposableLeadingSpan A q) (hq : q' ≤ q) :
    HasSimsDecomposableLeadingSpan A q' := by
  obtain ⟨u, v, hmem, hind⟩ := h
  refine ⟨u ∘ Fin.castLE hq, v ∘ Fin.castLE hq, fun i => hmem (Fin.castLE hq i), ?_⟩
  exact hind.comp (Fin.castLE hq) (Fin.castLE_injective hq)

namespace SimsOuterProfile.Witness

variable {P : SimsOuterProfile m d c} {G : Type*} [Group G] [Finite G]

/-- Charge one decomposable first table, the remaining leading digits,
and the positive-excess continuations for this witness. -/
noncomputable def decomposableBracketExponent (W : P.Witness G) (q : ℕ) : ℕ :=
  let d := P.layout.layerSize 1
  let r := P.layout.layerSize 2
  (r ^ 2 + 2 * d * q + (r - q) * d.choose 2) +
    (P.sites.leadingTailCost P.radixExponent +
      ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost W.chart.actual (j + 1))

/-- The bracket budget is determined by the common outer profile. -/
theorem decomposableBracketExponent_eq {H : Type*} [Group H] [Finite H]
    (W : P.Witness G) (V : P.Witness H) (q : ℕ) :
    W.decomposableBracketExponent q = V.decomposableBracketExponent q := by
  have hsum :
      (∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost W.chart.actual (j + 1)) =
      ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1) := by
    apply Finset.sum_congr rfl
    intro j _
    have hj : 0 < 2 + (j + 1) := by omega
    simp only [SimsCurrentSites.positiveExcessCost, W.radix, V.radix,
      W.breadth _ hj, V.breadth _ hj]
  unfold decomposableBracketExponent
  rw [hsum]

end SimsOuterProfile.Witness

/-- Choose a reference witness for each distinct power array and add the
class counts within those arrays. -/
theorem gWith_simsDecomposableOuterProfile_le (P : SimsOuterProfile m d c) (q B : ℕ)
    (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (hbudget : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → ∀ W : P.Witness G,
      HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable q → W.decomposableBracketExponent q ≤ B) :
    gWith (fun G => ∃ W : P.Witness G, HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable q) (2 ^ m) ≤
      2 ^ (simsPowerArrayExponent P.layout P.radixExponent c + B) := by
  refine gWith_simsOuterProfilePowerUnion_le P
    (fun _ W => HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable q) B ?_
  intro G hG W hw
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  exact (gWith_simsDecomposableProfilePower_le W q h₂).trans
    (Nat.pow_le_pow_right (by decide) (hbudget G hG W hw))

/-- A family covered by the decomposable profiles pays for each outer code
once and uses the budget for its realized chart. -/
theorem gWith_le_simsDecomposableProfileUnion {B : ℕ} (family : FiniteGrp.{0} → Prop)
    (hm : 0 < m) (hc : 3 ≤ c) (q : SimsOuterProfile m d c → ℕ)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → family G →
      ∃ (P : SimsOuterProfile m d c) (W : P.Witness G),
        (∀ j, P.radixExponent 2 j = 1) ∧ HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (q P))
    (hbudget : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → family G →
      ∀ (P : SimsOuterProfile m d c) (W : P.Witness G),
        (∀ j, P.radixExponent 2 j = 1) → HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (q P) →
          simsPowerArrayExponent P.layout P.radixExponent c + W.decomposableBracketExponent (q P) ≤ B) :
    gWith family (2 ^ m) ≤
      (2 ^ (m - 1) * (2 ^ (m + c) * ((d + 1) * (m ^ (d + 2 * (m - d)) * 2 ^ m)))) * 2 ^ B := by
  classical
  let I := {P : SimsOuterProfile m d c // ∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ m ∧ family G ∧
    ∃ W : P.Witness G, (∀ j, P.radixExponent 2 j = 1) ∧ HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (q P)}
  let : Fintype I := Fintype.ofFinite _
  let F (P : I) (G : FiniteGrp.{0}) :=
    ∃ W : P.val.Witness G, HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable (q P.val)
  have hcount (P : I) : gWith (F P) (2 ^ m) ≤ 2 ^ B := by
    obtain ⟨G, hG, hg, W, h₂, hW⟩ := P.property
    have he := hbudget G hG hg P.val W h₂ hW
    exact (gWith_simsDecomposableOuterProfile_le P.val (q P.val)
      (W.decomposableBracketExponent (q P.val)) h₂
      (fun _ _ V _ => (V.decomposableBracketExponent_eq W _).le)).trans
        (Nat.pow_le_pow_right (by decide) he)
  calc
    _ ≤ ∑ P : I, gWith (F P) (2 ^ m) := by
      apply gWith_le_sum_of_order_cover
      intro G hG hg
      obtain ⟨P, W, h₂, hW⟩ := hcover G hG hg
      exact ⟨⟨P, G, hG, hg, W, h₂, hW⟩, W, hW⟩
    _ ≤ ∑ _ : I, 2 ^ B := Finset.sum_le_sum fun P _ => hcount P
    _ = Nat.card I * 2 ^ B := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _
      ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans (card_simsOuterProfile_le hm hc))

end Erdos1160.Higman
