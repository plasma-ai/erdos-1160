module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Every finite group in which all squares are trivial has binary vector coordinates. -/
theorem finite_mulEquiv_binary_of_sq_eq_one {G : Type*} [Group G] [Finite G]
    (hsq : ∀ g : G, g ^ 2 = 1) : ∃ d : ℕ, Nonempty (G ≃* Multiplicative (Fin d → ZMod 2)) := by
  have hinv (g : G) : g⁻¹ = g := by
    apply mul_left_cancel (a := g)
    rw [mul_inv_cancel, ← pow_two, hsq]
  let : CommGroup G :=
    { ‹Group G› with
      mul_comm := fun g h => calc
        g * h = (g * h)⁻¹ := (hinv _).symm
        _ = h⁻¹ * g⁻¹ := mul_inv_rev _ _
        _ = h * g := by rw [hinv h, hinv g] }
  let : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule fun x => by
    apply Additive.toMul.injective
    exact hsq x.toMul
  let : Module.Finite (ZMod 2) (Additive G) := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) (Additive G)
  exact ⟨_, ⟨AddEquiv.toMultiplicativeRight b.equivFun.toAddEquiv⟩⟩

/-- A quotient by a normal subgroup containing all squares has binary vector coordinates. -/
theorem finite_quotient_mulEquiv_binary_of_sq_mem {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hsq : ∀ g : G, g ^ 2 ∈ N) :
    ∃ d : ℕ, Nonempty ((G ⧸ N) ≃* Multiplicative (Fin d → ZMod 2)) := by
  apply finite_mulEquiv_binary_of_sq_eq_one
  intro x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).2 (hsq g)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finite_quotient_mulEquiv_binary_of_sq_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finite_quotient_mulEquiv_binary_of_sq_mem
