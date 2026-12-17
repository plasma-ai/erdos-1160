module

public import Erdos1160.HigmanSimsBinaryLeadingRead
public import Erdos1160.HigmanSimsLeadingWedgeRows
public import Erdos1160.HigmanSimsRestrictedFirstTable

import Erdos1160.HigmanSimsZeroLayerTransport

/-!
# A decomposable leading-table bound with the actual Sims continuations
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {m d c : ℕ} {P : SimsOuterProfile m d c}
variable {G : Type*} [Group G] [Finite G]

namespace SimsOuterProfile.Witness.BinaryLeadingData

variable {W : P.Witness G} (D : BinaryLeadingData W)

/-- The coefficient table of the actual pairing is the stored binary table. -/
theorem firstBinaryTable_eq :
    W.chart.firstBinaryTable = simsLeadingTable D.pairing (Pi.basisFun 𝔽₂ _) (Pi.basisFun 𝔽₂ _) := by
  funext t p
  change (W.chart.bracket (P.layout.locate 1 p.val.1) (P.layout.locate 1 p.val.2)
    (P.layout.locate 2 t) : 𝔽₂) =
    (Pi.basisFun 𝔽₂ _).coord t (D.pairing (Pi.basisFun 𝔽₂ _ p.val.1) (Pi.basisFun 𝔽₂ _ p.val.2))
  rw [← D.entry p.val.1 p.val.2 p.property t, ZMod.natCast_zmod_val]
  simp only [Module.Basis.coord_apply, Pi.basisFun_repr]

/-- A hyperplane with small image in the actual second-layer bracket gives
the corresponding independent decomposable forms of the stored table. -/
theorem hasDecomposableFirstTable_of_hyperplane
    (α : Module.Dual 𝔽₂ (SimsBinaryLayer P 1)) (z : SimsBinaryLayer P 1) (hz : α z = 1)
    (U : Submodule 𝔽₂ (SimsBinaryLayer P 2))
    (hU : ∀ x y, α x = 0 → α y = 0 → D.pairing x y ∈ U) :
    HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable
      (P.layout.layerSize 2 - Module.finrank 𝔽₂ U) := by
  have hs : Submodule.span 𝔽₂ {w | ∃ x y, D.pairing x y = w} = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 2))).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨_, _, D.pivot i⟩
  have h := hasSimsDecomposableLeadingSpan_of_hyperplane
    D.pairing (Pi.basisFun 𝔽₂ _) (Pi.basisFun 𝔽₂ _) D.alternating hs α z hz U hU
  rwa [← D.firstBinaryTable_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h

end SimsOuterProfile.Witness.BinaryLeadingData

/-- Once the power words are fixed, use the decomposable-table alphabet for
the first bracket rows and count the remaining digits through the usual
positive-excess continuations. -/
theorem gWith_simsDecomposableProfilePower_le {R : Type} [Group R] [Finite R]
    [Group.IsNilpotent R] (V : P.Witness R) (q : ℕ) (h₂ : ∀ j, P.radixExponent 2 j = 1) :
    let r := P.layout.layerSize 2
    gWith (fun G => ∃ W : P.Witness G, W.chart.power = V.chart.power ∧
      HasSimsDecomposableLeadingSpan W.chart.firstBinaryTable q) (2 ^ m) ≤
      2 ^ ((r ^ 2 + 2 * P.layout.layerSize 1 * q + (r - q) * (P.layout.layerSize 1).choose 2) +
        (P.sites.leadingTailCost P.radixExponent +
          ∑ j ∈ Finset.range (c - 2), P.sites.positiveExcessCost V.chart.actual (j + 1))) := by
  intro r
  let tables : Set (SimsFirstBinaryTable P.layout) := {A | HasSimsDecomposableLeadingSpan A q}
  let anchor : SimsCurrentWitness P.sites V.chart 0 :=
    { carrier := R
      chart := V.chart
      prior := SimsStoredChartPrefix.zero_of_blocks_power (fun _ _ _ => rfl) rfl
      boundedPower := V.boundedPower
      bounded := fun p q _ => V.boundedBracket p q
      second := V.second
      third := V.third }
  have hr (j : Fin (P.layout.layerSize 2)) : V.chart.actual.radixExponent 2 j = 1 := by
    rw [V.radix]
    exact h₂ j
  refine (gWith_le_simsRestrictedFirstTables_of_cover tables hr P.breadth anchor V.breadth
    _ c P.2.1.val.property ?_).trans ?_
  · rintro G _ ⟨W, hpower, htable⟩
    have hpre : SimsStoredChartPrefix W.chart V.chart (Finset.univ.sup P.layout.weight + 1) 0 :=
      SimsStoredChartPrefix.zero_of_blocks_power
        (fun j _ _ => congrArg List.ofFn (congrFun (W.radix.trans V.radix.symm) j)) hpower
    exact ⟨W.chart, hpre, W.boundedPower, fun p q _ => W.boundedBracket p q, W.second, W.third,
      htable, W.breadth⟩
  · rw [show anchor.chart.actual = V.chart.actual from rfl, V.radix]
    exact (Nat.mul_le_mul_right _ (card_simsDecomposableLeadingMatrices_le (P.layout.layerSize 1) r q)).trans_eq
      (pow_add _ _ _).symm

end Erdos1160.Higman
