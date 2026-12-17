module

public import Erdos1160.HigmanOrdinaryLeadingStructure
public import Erdos1160.HigmanSimsLeadingBasis

/-!
# Sims flags of the ordinary leading commutator pairing
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open CyclicChartAttachment Subgroup

local notation "𝔽₂" => ZMod 2

/-- The binary ordinary leading pairing of a finite group admits a least-dimensional
Sims core with an actual group lift for every generator. -/
theorem exists_ordinarySimsFlag (G : Type*) [Group G] [Finite G] :
    ∃ (β : FirstSpace G →ₗ[𝔽₂] FirstSpace G →ₗ[𝔽₂] OrdinaryLeadingSpace G)
      (l : List (FirstSpace G)) (x : Fin l.length → G),
      (∀ a, β a a = 0) ∧ SimsFlag β l ∧
      Submodule.map₂ β (simsListSpan 𝔽₂ l) (simsListSpan 𝔽₂ l) = ⊤ ∧
      (∀ U : Submodule 𝔽₂ (FirstSpace G), Submodule.map₂ β U U = ⊤ →
        l.length ≤ Module.finrank 𝔽₂ U) ∧
      (∀ i, firstClass (x i) = simsGenerator l i) ∧
      ∀ i j, β (simsGenerator l i) (simsGenerator l j) = ordinaryCommutatorClass (x i) (x j) := by
  classical
  let : Finite (FirstSpace G) := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : FiniteDimensional 𝔽₂ (FirstSpace G) := Module.Finite.of_finite
  obtain ⟨β, hβ, hcomm⟩ := exists_ordinaryLeadingCommutatorPairing G
  have hspan : Submodule.map₂ β ⊤ ⊤ = ⊤ := by
    apply top_unique
    rw [← ordinaryLeadingCommutatorPairing_span_eq_top β hcomm]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact Submodule.apply_mem_map₂ β Submodule.mem_top Submodule.mem_top
  obtain ⟨l, hflag, hfull, hmin⟩ := exists_simsFlag β hβ hspan
  have hs : Function.Surjective (firstClass (G := G)) := by
    intro v
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective ((SecondLayer G).subgroupOf (⊤ : Subgroup G))
      v.toMul
    exact ⟨a.val, congrArg Additive.ofMul ha⟩
  choose x hx using fun i : Fin l.length => hs (simsGenerator l i)
  exact ⟨β, l, x, hβ, hflag, hfull, hmin, hx, fun i j => by rw [← hx i, ← hx j, hcomm]⟩

/-- The defining basis consists of projected commutators of actual core
generators. The first indices are distinct within each block. -/
theorem exists_ordinarySimsDefiningBasis (G : Type*) [Group G] [Finite G] :
    ∃ (β : FirstSpace G →ₗ[𝔽₂] FirstSpace G →ₗ[𝔽₂] OrdinaryLeadingSpace G)
      (l : List (FirstSpace G)) (x : Fin l.length → G)
      (piv : ∀ i : Fin l.length,
        Fin (Module.finrank 𝔽₂ (SimsBracketBlock β l i.val)) ↪ Fin i.val)
      (B : Module.Basis (SimsDefiningIndex β l) 𝔽₂ (OrdinaryLeadingSpace G)),
      (∀ a, β a a = 0) ∧ SimsFlag β l ∧ simsBracketPrefix β l l.length = ⊤ ∧
      (∀ U : Submodule 𝔽₂ (FirstSpace G), Submodule.map₂ β U U = ⊤ →
        l.length ≤ Module.finrank 𝔽₂ U) ∧
      (∀ i, firstClass (x i) = simsGenerator l i) ∧
      ∀ p, B p = ordinaryCommutatorClass (x (Fin.castLE p.1.isLt.le (piv p.1 p.2))) (x p.1) := by
  let : Finite (OrdinaryLeadingSpace G) := finite_exponentTwoLayerSpace (commutator G)
  let : FiniteDimensional 𝔽₂ (OrdinaryLeadingSpace G) := Module.Finite.of_finite
  obtain ⟨β, l, x, hβ, hflag, hfull, hmin, hx, hcomm⟩ := exists_ordinarySimsFlag G
  have hFull : simsBracketPrefix β l l.length = ⊤ := by
    simpa [simsBracketPrefix, simsPrefix_length] using hfull
  obtain ⟨piv, B, hB⟩ := exists_simsLeadingBasis β hβ l hFull
  refine ⟨β, l, x, piv, B, hβ, hflag, hFull, hmin, hx, fun p => ?_⟩
  rw [hB]
  exact hcomm (Fin.castLE p.1.isLt.le (piv p.1 p.2)) p.1

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_ordinarySimsFlag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_ordinarySimsFlag

/-- info: 'Erdos1160.Higman.exists_ordinarySimsDefiningBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_ordinarySimsDefiningBasis
