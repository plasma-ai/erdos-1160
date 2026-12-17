module

public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Nonzero power sums of a finite set
-/

@[expose] public section

namespace Erdos1160

/-- A nonempty finite set of nonzero elements has a nonzero power sum in an
exponent at most its cardinality. -/
theorem exists_nonzero_power_sum {R : Type*} [CommRing R] [IsDomain R]
    (U : Finset R) (hU : U.Nonempty) (hn : ∀ u ∈ U, u ≠ 0) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ U.card ∧ ∑ u ∈ U, u ^ r ≠ 0 := by
  classical
  by_contra! h
  let e := U.equivFin.symm
  let f : Fin U.card → R := fun i => (e i).val
  have hf : Function.Injective f := fun _ _ hi => e.injective (Subtype.ext hi)
  have hf0 : f = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf fun i => by
    simp_rw [← pow_succ']
    rw [Equiv.sum_comp e (fun u : U => (u : R) ^ ((i : ℕ) + 1))]
    rw [Finset.sum_coe_sort U (fun u : R => u ^ ((i : ℕ) + 1))]
    exact h ((i : ℕ) + 1) (by omega) (by omega)
  obtain ⟨u, hu⟩ := hU
  have hzero := congrFun hf0 (e.symm ⟨u, hu⟩)
  exact hn u hu (by simpa [f] using hzero)

end Erdos1160
