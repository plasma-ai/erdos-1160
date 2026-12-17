module

public import Erdos1160.HigmanSimsBinaryScalarJacobi
public import Erdos1160.HigmanSimsDecomposableProfile
public import Erdos1160.HigmanSimsJacobiPairingCount
public import Erdos1160.HigmanSimsScalarActionCount

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Jointly count scalar Jacobi actions and the corresponding first tables
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {m d c : ℕ}

abbrev SimsProfileScalarAction (P : SimsOuterProfile m d c) :=
  SimsBinaryLayer P 1 →ₗ[𝔽₂] SimsBinaryLayer P 2 →ₗ[𝔽₂] 𝔽₂

abbrev SimsJacobiProfilePairings (P : SimsOuterProfile m d c) (a : ℕ) :=
  Σ Θ : SimsScalarActionsOfRank (P.layout.layerSize 1) (P.layout.layerSize 2) a,
    SimsScalarJacobiPairingFibre Θ.val
      (fun i => Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.a i)))
      (fun i => Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.b i)))
      (Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 2)))

private theorem finite_bilinearMaps {X Y Z : Type*}
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module 𝔽₂ X] [Module 𝔽₂ Y] [Module 𝔽₂ Z] [Finite X] [Finite Y] [Finite Z] :
    Finite (X →ₗ[𝔽₂] Y →ₗ[𝔽₂] Z) :=
  Finite.of_injective (fun f : X →ₗ[𝔽₂] Y →ₗ[𝔽₂] Z => fun x y => f x y)
    (fun _ _ h => LinearMap.ext fun x => LinearMap.ext fun y => congrFun (congrFun h x) y)

/-- Count an action and first table together, while keeping the prescribed
second-layer pivots fixed. -/
noncomputable def simsJacobiFirstTables (P : SimsOuterProfile m d c) (a : ℕ) :
    Set (SimsProfileScalarAction P × SimsFirstBinaryTable P.layout) :=
  Set.range fun B : SimsJacobiProfilePairings P a =>
    (B.1.val, simsLeadingTable B.2.val (Pi.basisFun 𝔽₂ _) (Pi.basisFun 𝔽₂ _))

/-- Charge the scalar action as well as the alternating coefficient table. -/
def simsJacobiFirstTableExponent (d k a : ℕ) : ℕ :=
  a * (d + k) + (k * (d.choose 2 - k) - (d.choose 3 - (d - a).choose 3 - a * k))

theorem card_simsJacobiFirstTables_le (P : SimsOuterProfile m d c) (a : ℕ) :
    Nat.card (simsJacobiFirstTables P a) ≤
      2 ^ simsJacobiFirstTableExponent (P.layout.layerSize 1) (P.layout.layerSize 2) a := by
  classical
  let d' := P.layout.layerSize 1
  let k := P.layout.layerSize 2
  let : Finite ((Fin d' → 𝔽₂) →ₗ[𝔽₂] (Fin k → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) := finite_bilinearMaps
  let : Finite ((Fin d' → 𝔽₂) →ₗ[𝔽₂] (Fin d' → 𝔽₂) →ₗ[𝔽₂] (Fin k → 𝔽₂)) := finite_bilinearMaps
  let Q := SimsScalarActionsOfRank d' k a
  let : Fintype Q := Fintype.ofFinite _
  let J := SimsJacobiProfilePairings P a
  have hQ (Θ : Q) :
      Nat.card (SimsScalarJacobiPairingFibre Θ.val
        (fun i => Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.a i)))
        (fun i => Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.b i)))
        (Pi.basisFun 𝔽₂ (Fin k))) ≤
        2 ^ (k * (d'.choose 2 - k) - (d'.choose 3 - (d' - a).choose 3 - a * k)) := by
    have hd' : Module.finrank 𝔽₂ (Fin d' → 𝔽₂) = d' := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    have hk : Module.finrank 𝔽₂ (Fin k → 𝔽₂) = k := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    simpa only [Θ.property] using card_simsScalarJacobiPairingFibre_le Θ.val hd' hk
      (fun i => Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.a i)))
      (fun i => Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.b i))) _
      (Pi.basisFun 𝔽₂ (Fin k)).linearIndependent
  let T (B : J) : simsJacobiFirstTables P a :=
    ⟨(B.1.val, simsLeadingTable B.2.val (Pi.basisFun 𝔽₂ _) (Pi.basisFun 𝔽₂ _)), ⟨B, rfl⟩⟩
  have hT : Function.Surjective T := by
    rintro ⟨_, B, rfl⟩
    exact ⟨B, rfl⟩
  have hJ : Nat.card J ≤ Nat.card Q * 2 ^ (k * (d'.choose 2 - k) -
      (d'.choose 3 - (d' - a).choose 3 - a * k)) := by
    unfold J SimsJacobiProfilePairings
    rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := Q)]
    exact (Finset.sum_le_sum fun Θ _ => hQ Θ).trans_eq (by simp)
  exact (Nat.card_le_card_of_surjective T hT).trans
    (hJ.trans ((Nat.mul_le_mul_right _ (card_simsScalarActionsOfRank_le d' k a)).trans_eq
      (pow_add _ _ _).symm))

/-- An actual binary scalar Jacobi action and its stored first table occur
in the joint alphabet at the rank of the action. -/
theorem SimsOuterProfile.Witness.BinaryScalarJacobiData.mem_jacobiFirstTables
    {P : SimsOuterProfile m d c} {G : Type*} [Group G] [Finite G] {W : P.Witness G}
    {D : W.BinaryLeadingData} {t : Fin (P.layout.layerSize 3)} (J : W.BinaryScalarJacobiData D t) :
    (J.action, W.chart.firstBinaryTable) ∈ simsJacobiFirstTables P (Module.finrank 𝔽₂ J.action.range) := by
  let Θ : SimsScalarActionsOfRank (P.layout.layerSize 1) (P.layout.layerSize 2)
      (Module.finrank 𝔽₂ J.action.range) := ⟨J.action, rfl⟩
  let B : SimsScalarJacobiPairingFibre Θ.val
      (fun i => Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.a i)))
      (fun i => Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.b i))) (Pi.basisFun 𝔽₂ _) :=
    ⟨D.pairing, D.alternating, fun x y z => by
      change J.action x (D.pairing y z) + J.action y (D.pairing z x) + J.action z (D.pairing x y) = 0
      rw [add_comm (J.action x (D.pairing y z) + J.action y (D.pairing z x)), ← add_assoc]
      exact J.jacobi x y z, D.pivot⟩
  refine ⟨⟨Θ, B⟩, ?_⟩
  change (J.action, simsLeadingTable D.pairing (Pi.basisFun 𝔽₂ _) (Pi.basisFun 𝔽₂ _)) = _
  exact congrArg (fun T => (J.action, T)) D.firstBinaryTable_eq.symm

end Erdos1160.Higman
