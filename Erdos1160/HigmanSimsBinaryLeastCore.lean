module

public import Erdos1160.HigmanSimsBinaryLeadingRead

import all Erdos1160.HigmanSimsPrescribedFirstSecond
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Least Sims cores in the actual binary leading coordinates
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open CyclicChartAttachment Subgroup

attribute [local instance] simsReadLayerCommGroup

local notation "𝔽₂" => ZMod 2

private noncomputable def simsReadBinaryProjection (G : Type*) [Group G] (j : ℕ) :
    SimsReadLayer G (j + 1) →* ExponentTwoLayerQuotient (simsOrdinaryCentralTerm G j) :=
  (ordinaryBinaryProjection G j).comp (simsWeightFactorEquivStrip G (j + 1)).symm.toMonoidHom

private theorem simsReadBinaryProjection_apply (G : Type*) [Group G] (j : ℕ)
    (u : simsOrdinaryCentralTerm G j) :
    simsReadBinaryProjection G j (simsWeightStripMap G (j + 1) (j + 1 + 1) u) =
      QuotientGroup.mk' _ u := by
  rw [← simsWeightFactorEquivStrip_apply_mk G (j + 1) u]
  change ordinaryBinaryProjection G j
    ((simsWeightFactorEquivStrip G (j + 1)).symm ((simsWeightFactorEquivStrip G (j + 1))
      (QuotientGroup.mk' _ u))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

private theorem simsReadBinaryProjection_additive_surjective (G : Type*) [Group G] (j : ℕ) :
    Function.Surjective (simsReadBinaryProjection G j).toAdditive := by
  intro z
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective _ z.toMul
  refine ⟨Additive.ofMul (simsWeightStripMap G (j + 1) (j + 1 + 1) u), ?_⟩
  exact congrArg Additive.ofMul ((simsReadBinaryProjection_apply G j u).trans hu)

variable {G : Type*} [Group G] [Finite G] {m d c : ℕ}
variable {P : SimsOuterProfile m d c} {W : P.Witness G}

/-- The binary coordinate pairing maps to the intrinsic pairing by the
canonical quotients of the first two ordinary layers. -/
theorem SimsOuterProfile.Witness.BinaryLeadingData.exists_intrinsicProjections
    (D : SimsOuterProfile.Witness.BinaryLeadingData W) (S : SimsPrescribedFirstSecond G) :
    ∃ (π₁ : SimsBinaryLayer P 1 →ₗ[𝔽₂] FirstSpace G)
      (π₂ : SimsBinaryLayer P 2 →ₗ[𝔽₂] OrdinaryLeadingSpace G),
      Function.Surjective π₁ ∧ Function.Surjective π₂ ∧
      S.pairing.compl₁₂ π₁ π₁ = D.pairing.compr₂ π₂ := by
  let π₁ : SimsBinaryLayer P 1 →ₗ[𝔽₂] FirstSpace G :=
    ((simsReadBinaryProjection G 0).toAdditive.comp D.first.symm.toAddMonoidHom).toZModLinearMap 2
  let π₂ : SimsBinaryLayer P 2 →ₗ[𝔽₂] OrdinaryLeadingSpace G :=
    ((simsReadBinaryProjection G 1).toAdditive.comp D.second.symm.toAddMonoidHom).toZModLinearMap 2
  refine ⟨π₁, π₂, (simsReadBinaryProjection_additive_surjective G 0).comp D.first.symm.surjective,
    (simsReadBinaryProjection_additive_surjective G 1).comp D.second.symm.surjective, ?_⟩
  let read (u : simsWeightSubgroup G 1) : SimsReadAddLayer G 1 :=
    Additive.ofMul (simsWeightStripMap G 1 2 u)
  have hread : Function.Surjective read :=
    Additive.ofMul.surjective.comp (simsWeightStripMap_surjective G 1 2)
  have h₁ (u : simsWeightSubgroup G 1) : π₁ (D.first (read u)) = firstClass (u : G) := by
    change Additive.ofMul (simsReadBinaryProjection G 0 (D.first.symm (D.first (read u))).toMul) = _
    rw [D.first.symm_apply_apply]
    exact congrArg Additive.ofMul (simsReadBinaryProjection_apply G 0 u)
  have h₂ (u : simsWeightSubgroup G 2) :
      π₂ (D.second (Additive.ofMul (simsWeightStripMap G 2 3 u))) =
        Additive.ofMul (QuotientGroup.mk' ((exponentTwoLayer (commutator G)).subgroupOf (commutator G)) u) := by
    change Additive.ofMul (simsReadBinaryProjection G 1
      (D.second.symm (D.second (Additive.ofMul (simsWeightStripMap G 2 3 u)))).toMul) = _
    rw [D.second.symm_apply_apply]
    exact congrArg Additive.ofMul (simsReadBinaryProjection_apply G 1 u)
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨u, rfl⟩ := (D.first.surjective.comp hread) x
  obtain ⟨v, rfl⟩ := (D.first.surjective.comp hread) y
  change S.pairing (π₁ (D.first (read u))) (π₁ (D.first (read v))) =
    π₂ (D.pairing (D.first (read u)) (D.first (read v)))
  rw [h₁, h₁, S.pairing_eq, D.actual, show simsRightHomogeneousBracket G 1 1 (read u) (read v) = _ from
    simsRightHomogeneousBracket_actual Nat.zero_lt_one Nat.zero_lt_one u v, h₂]
  rfl

/-- Any subspace generating the second layer in actual binary coordinates
has dimension at least the size of the intrinsic least Sims core. -/
theorem SimsPrescribedFirstSecond.flag_length_le_finrank_of_binaryLeading
    (S : SimsPrescribedFirstSecond G) (D : SimsOuterProfile.Witness.BinaryLeadingData W)
    (U : Submodule 𝔽₂ (SimsBinaryLayer P 1)) (hU : Submodule.map₂ D.pairing U U = ⊤) :
    S.flag.length ≤ Module.finrank 𝔽₂ U := by
  obtain ⟨π₁, π₂, _, hπ₂, hpair⟩ := D.exists_intrinsicProjections S
  have hspan : Submodule.map₂ S.pairing (U.map π₁) (U.map π₁) = ⊤ := by
    rw [Submodule.map₂_map_map, hpair, ← Submodule.map_map₂, hU, Submodule.map_top,
      LinearMap.range_eq_top.mpr hπ₂]
  exact (S.minimal _ hspan).trans (Submodule.finrank_map_le _ _)

/-- The core size of a profile realized by a prescribed least-core chart
inherits the same dimension bound. -/
theorem SimsOuterProfile.Witness.BinaryLeadingData.coreSize_le_finrank_of_spanning
    (D : SimsOuterProfile.Witness.BinaryLeadingData W) (S : SimsPrescribedFirstSecond G)
    (hcore : P.coreSize = S.flag.length)
    (U : Submodule 𝔽₂ (SimsBinaryLayer P 1)) (hU : Submodule.map₂ D.pairing U U = ⊤) :
    P.coreSize ≤ Module.finrank 𝔽₂ U := by
  rw [hcore]
  exact S.flag_length_le_finrank_of_binaryLeading D U hU

end Erdos1160.Higman
