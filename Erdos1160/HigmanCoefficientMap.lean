module

public import Erdos1160.HigmanGroup
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.StdBasis

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {d k : ℕ}

/-- The diagonal and upper-triangular monomials in a binary vector. -/
def quadraticCoordinates (v : Fin d → ZMod 2) : Idx d → ZMod 2 :=
  fun p => v p.val.1 * v p.val.2

/-- A coefficient family sends each coordinate basis vector to its assigned coefficient. -/
def coefficientLinearMap (b : Idx d → Fin k → ZMod 2) :
    (Idx d → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
  Fintype.linearCombination (ZMod 2) b

/-- Evaluating the linear coefficient map at the quadratic coordinates recovers `quad`. -/
theorem coefficientLinearMap_quadraticCoordinates (b : Idx d → Fin k → ZMod 2)
    (v : Fin d → ZMod 2) : coefficientLinearMap b (quadraticCoordinates v) = quad b v := by
  ext l
  simp [coefficientLinearMap, Fintype.linearCombination_apply, quadraticCoordinates, quad, beta,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem coefficientLinearMap_surjective_iff (b : Idx d → Fin k → ZMod 2) :
    Function.Surjective (coefficientLinearMap b) ↔ Spans b := by
  rw [← LinearMap.range_eq_top, coefficientLinearMap, Fintype.range_linearCombination, Spans]

theorem coefficientLinearMap_on_single (b : Idx d → Fin k → ZMod 2) (p : Idx d) :
    coefficientLinearMap b (Pi.single p 1) = b p := by
  simp [coefficientLinearMap]

theorem coefficientLinearMap_of_single
    (f : (Idx d → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)) :
    coefficientLinearMap (fun p => f (Pi.single p 1)) = f := by
  apply (Pi.basisFun (ZMod 2) (Idx d)).ext
  intro p
  rw [Pi.basisFun_apply, coefficientLinearMap_on_single]

/-- The spanning families are exactly the surjective linear maps on the
quadratic coordinate space, with inverse defined on the coordinate basis. -/
def spanningFamilyEquivSurjectiveLinearMap (d k : ℕ) :
    {b : Idx d → Fin k → ZMod 2 // Spans b} ≃
      {f : (Idx d → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) // Function.Surjective f} where
  toFun b := ⟨coefficientLinearMap b.val, (coefficientLinearMap_surjective_iff _).mpr b.property⟩
  invFun f := ⟨fun p => f.val (Pi.single p 1), (coefficientLinearMap_surjective_iff _).mp (by
    rw [coefficientLinearMap_of_single]
    exact f.property)⟩
  left_inv b := Subtype.ext (funext (coefficientLinearMap_on_single b.val))
  right_inv f := Subtype.ext (coefficientLinearMap_of_single f.val)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.spanningFamilyEquivSurjectiveLinearMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.spanningFamilyEquivSurjectiveLinearMap
