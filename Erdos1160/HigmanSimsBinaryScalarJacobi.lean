module

public import Erdos1160.HigmanSimsBinaryLeadingRead

import Erdos1160.HigmanSimsOrdinaryJacobi
import Erdos1160.HigmanSimsOrdinaryRowRead
import Erdos1160.HigmanSimsTransportedLeadingBrackets

meta import Lean.Elab.Tactic.Omega

/-!
# Read scalar Jacobi constraints from the third ordinary layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

attribute [local instance] simsReadLayerCommGroup

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {m d c : ℕ} {P : SimsOuterProfile m d c}
variable {G : Type*} [Group G] [Finite G]

namespace SimsOuterProfile.Witness

/-- The scalar weight-three bracket in the original first- and second-layer
bases, with its exact stored digits and its constraint on the first table. -/
structure BinaryScalarJacobiData (W : P.Witness G) (D : BinaryLeadingData W)
    (t : Fin (P.layout.layerSize 3)) where
  action : SimsBinaryLayer P 1 →ₗ[𝔽₂] SimsBinaryLayer P 2 →ₗ[𝔽₂] 𝔽₂
  entry : ∀ p q, (action (Pi.basisFun 𝔽₂ _ q) (Pi.basisFun 𝔽₂ _ p)).val =
    W.chart.bracket (P.layout.locate 2 p) (P.layout.locate 1 q) (P.layout.locate 3 t)
  jacobi : ∀ x y z, action z (D.pairing x y) + action x (D.pairing y z) +
    action y (D.pairing z x) = 0
  nonzero : action ≠ 0

variable [Group.IsNilpotent G]

/-- A binary third layer supplies one such constraint at each coordinate.
The prescribed third pivot makes each of these scalar actions nonzero. -/
theorem exists_actualBinaryScalarJacobiData (W : P.Witness G) (D : BinaryLeadingData W)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (t : Fin (P.layout.layerSize 3)) :
    ∃ (J : BinaryScalarJacobiData W D t) (E : SimsReadAddLayer G 3 ≃+ SimsBinaryLayer P 3),
      ∀ x y, J.action (D.first y) (D.second x) = E (simsRightHomogeneousBracket G 2 1 x y) t := by
  classical
  obtain ⟨E, hE⟩ := W.exists_binaryLayerCoordinates 2 h₃
  let op := simsTransportBracket D.second D.first E (simsRightHomogeneousBracket G 2 1)
  let μ := (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom).comp op).toZModLinearMap 2
  let Θ : SimsBinaryLayer P 1 →ₗ[𝔽₂] SimsBinaryLayer P 2 →ₗ[𝔽₂] 𝔽₂ :=
    μ.flip.compr₂ (LinearMap.proj t)
  have hactual (x : SimsReadAddLayer G 2) (y : SimsReadAddLayer G 1) :
      Θ (D.first y) (D.second x) = E (simsRightHomogeneousBracket G 2 1 x y) t := by
    change E (simsRightHomogeneousBracket G 2 1 (D.second.symm (D.second x))
      (D.first.symm (D.first y))) t = _
    rw [D.second.symm_apply_apply, D.first.symm_apply_apply]
  have hentry (p : Fin (P.layout.layerSize 2)) (q : Fin (P.layout.layerSize 1)) :
      (Θ (Pi.basisFun 𝔽₂ _ q) (Pi.basisFun 𝔽₂ _ p)).val =
        W.chart.bracket (P.layout.locate 2 p) (P.layout.locate 1 q) (P.layout.locate 3 t) := by
    have hord : P.layout.locate 2 p < P.layout.locate 1 q := by
      apply lt_of_not_ge
      intro h
      have hw := P.layout.antitone_weight h
      rw [P.layout.locate_weight, P.layout.locate_weight] at hw
      omega
    have hrow := W.chart.homogeneousBracket_eq_sliceValue _ _ hord
      (P.layout.locate_weight 2 p) (P.layout.locate_weight 1 q)
    rw [W.chart.actual.sliceValue_finRange] at hrow
    rw [← D.first_mark q, ← D.second_mark p, hactual, hrow, map_sum]
    let digit (j : Fin (P.layout.layerSize 3)) :=
      W.chart.bracket (P.layout.locate 2 p) (P.layout.locate 1 q) (P.layout.locate 3 j)
    change ((∑ j, E (digit j • W.layerMark 3 j)) t).val = digit t
    have hs : (∑ j, E (digit j • W.layerMark 3 j)) =
        ∑ j, digit j • Pi.basisFun 𝔽₂ _ j := by
      exact Finset.sum_congr rfl fun j _ => by rw [map_nsmul, hE]
    rw [hs, Finset.sum_apply]
    simp only [Pi.basisFun_apply, Pi.single_apply, Pi.smul_apply, nsmul_eq_mul]
    rw [Finset.sum_eq_single t]
    · simp only [ite_true, mul_one]
      apply ZMod.val_natCast_of_lt
      have hbound := W.boundedBracket (P.layout.locate 2 p) (P.layout.locate 1 q) (P.layout.locate 3 t)
      rwa [W.chart.actual.rawRadix_locate 3 (by decide), W.radix, h₃, pow_one] at hbound
    · intro j _ hj
      simp [hj.symm]
    · simp
  refine ⟨⟨Θ, hentry, ?_, ?_⟩, E, hactual⟩
  · intro x y z
    obtain ⟨x, rfl⟩ := D.first.surjective x
    obtain ⟨y, rfl⟩ := D.first.surjective y
    obtain ⟨z, rfl⟩ := D.first.surjective z
    simp only [D.actual, hactual]
    have hj := congrArg (fun w => E w t) (simsRightHomogeneousBracket_jacobi_one x y z)
    simpa only [map_add, map_zero, Pi.add_apply, Pi.zero_apply] using hj
  · intro hz
    have h := hentry (P.sites.thirdSite t).1 (P.sites.core (P.sites.thirdSite t).2)
    change (Θ _ _).val =
      W.chart.bracket (P.layout.locate 2 (P.sites.thirdSite t).1)
        (P.sites.mark (P.sites.thirdSite t).2) (P.layout.locate 3 t) at h
    rw [hz, LinearMap.zero_apply, LinearMap.zero_apply, W.third t] at h
    simp at h

/-- Each binary third-layer coordinate yields scalar Jacobi data. -/
theorem nonempty_binaryScalarJacobiData (W : P.Witness G) (D : BinaryLeadingData W)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (t : Fin (P.layout.layerSize 3)) :
    Nonempty (BinaryScalarJacobiData W D t) := by
  obtain ⟨J, _, _⟩ := W.exists_actualBinaryScalarJacobiData D h₃ t
  exact ⟨J⟩

end SimsOuterProfile.Witness

end Erdos1160.Higman
