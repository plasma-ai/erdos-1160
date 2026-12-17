module

public import Erdos1160.HigmanSimsSelectedActualRecovery

/-!
# Cyclic mixed slices from paired core representatives
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

variable {P W A : Type*} [Group P] [Group W] [CommGroup A]
variable {R S N : Subgroup P}

/-- The paired core brackets may lie in a stronger second strip than the
whole derived subgroup. Killing the next degree still gives cyclic slices
on their common second quotient and the actual inverse-first mixed words. -/
theorem exists_simsCyclicMixedSlices {s : ℕ}
    (hRS : ⁅R, ⊤⁆ ≤ S) (hSN : ⁅S, ⊤⁆ ≤ N) (hNS : N ≤ S)
    (χ : S →* A) (hχ : ∀ v : S, (v : P) ∈ N → χ v = 1)
    (π : R →* W) (hπ : Function.Surjective π) (hker : π.ker.map R.subtype ≤ S)
    (x : Fin s → P) (hcore : ∀ a b, ⁅x a, x b⁆ ∈ R) :
    let u (a b : Fin s) : R := ⟨⁅x a, x b⁆, hcore a b⟩
    ∃ δ : Fin s → W →* A,
      (∀ k v, δ k (π v) = χ (simsComparisonCommutator hRS v⁻¹ (x k)⁻¹)) ∧
      ∀ a b k, δ k (π (u a b)) * δ a (π (u b k)) * δ b (π (u k a)) = 1 := by
  classical
  let : S.Normal := commutator_top_right_le_iff.mp (hSN.trans hNS)
  let u (a b : Fin s) : R := ⟨⁅x a, x b⁆, hcore a b⟩
  have hconj (p : P) (z : S) : χ (MulAut.conjNormal p z) = χ z := by
    have he : ⁅(z : P), p⁆ ∈ N := hSN (commutator_mem_commutator z.property (mem_top p))
    let err : S := ⟨⁅(z : P), p⁆, hNS he⟩
    have hkill : χ err = 1 := hχ _ he
    have hword : MulAut.conjNormal p z = err⁻¹ * z := by
      apply Subtype.ext
      change p * (z : P) * p⁻¹ = ⁅(z : P), p⁆⁻¹ * (z : P)
      rw [commutatorElement_inv, ← conj_eq_commutatorElement_mul, MulAut.conj_apply]
    rw [hword, map_mul, map_inv, hkill, inv_one, one_mul]
  choose δ hδ using fun k => exists_simsComparisonSlice hRS χ hconj π hπ hker (x k)
  refine ⟨δ, fun k v => (hδ k v).trans (simsComparisonCommutator_inv_inv hRS χ hconj v (x k)).symm,
    fun a b k => ?_⟩
  have hinv (v : R) (p q : P) :
      χ (simsComparisonCommutator hRS v (p * q * p⁻¹)) =
        χ (simsComparisonCommutator hRS v q) := by
    let f := simsComparisonRight hRS χ hconj v
    change f (p * q * p⁻¹) = f q
    rw [map_mul, map_mul, map_inv, mul_comm (f p) (f q), mul_inv_cancel_right]
  have hword : simsComparisonCommutator hRS (u a b) (x b * x k * (x b)⁻¹) *
      simsComparisonCommutator hRS (u b k) (x k * x a * (x k)⁻¹) *
      simsComparisonCommutator hRS (u k a) (x a * x b * (x a)⁻¹) = 1 :=
    Subtype.ext (commutatorElement_commutatorElement_conj_mul (x a) (x b) (x k))
  simpa only [hδ, map_mul, map_one, hinv] using congrArg χ hword

end Erdos1160.Higman
