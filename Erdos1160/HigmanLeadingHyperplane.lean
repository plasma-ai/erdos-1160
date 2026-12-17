module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.LinearCombination

/-!
# Alternating forms that vanish on a hyperplane
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- An alternating form vanishing on the kernel of a covector is the wedge
of that covector and the form evaluated at a normalized transverse vector. -/
theorem alternating_eq_wedge_of_vanish_on_hyperplane (α : V →ₗ[K] K)
    (B : BilinForm K V) (halt : B.IsAlt) (v : V) (hv : α v = 1)
    (hzero : ∀ x y, α x = 0 → α y = 0 → B x y = 0) (x y : V) :
    B x y = α x * B v y - α y * B v x := by
  have hx : α (x - α x • v) = 0 := by simp [hv]
  have hy : α (y - α y • v) = 0 := by simp [hv]
  have hz := hzero _ _ hx hy
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    halt.self_eq_zero, mul_zero, sub_zero] at hz
  rw [← halt.neg_eq v x] at hz
  linear_combination hz

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Compose an alternating commutator pairing with a functional on its output. -/
def scalarLeadingForm (β : V →ₗ[K] V →ₗ[K] W) : Module.Dual K W →ₗ[K] BilinForm K V where
  toFun a :=
    { toFun := fun x => a.comp (β x)
      map_add' := by
        intro x y
        ext z
        simp
      map_smul' := by
        intro k x
        ext z
        simp }
  map_add' := by
    intro a b
    ext x y
    rfl
  map_smul' := by
    intro k a
    ext x y
    rfl

theorem scalarLeadingForm_injective (β : V →ₗ[K] V →ₗ[K] W)
    (hspan : Submodule.span K {w | ∃ x y, β x y = w} = ⊤) :
    Function.Injective (scalarLeadingForm β) := by
  intro a b hab
  have hz : Submodule.span K {w | ∃ x y, β x y = w} ≤ (a - b).ker := by
    apply Submodule.span_le.mpr
    rintro w ⟨x, y, rfl⟩
    have h := congrArg (fun B : BilinForm K V => B x y) hab
    change a (β x y) = b (β x y) at h
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr h)
  rw [hspan] at hz
  ext w
  have hw := hz (Submodule.mem_top (R := K) (x := w))
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hw

private theorem independent_basis_inclusion {ι A : Type*} [AddCommGroup A] [Module K A]
    (U : Submodule K A) (b : Module.Basis ι K U) :
    LinearIndependent K (fun i => (b i : A)) :=
  b.linearIndependent.map' U.subtype U.ker_subtype

/-- The dual of the unrestricted output contains one independent scalar
form for each dimension outside the span of the hyperplane values. -/
theorem exists_scalarLeadingWedges_of_hyperplane [FiniteDimensional K W]
    (β : V →ₗ[K] V →ₗ[K] W) (halt : ∀ x, β x x = 0)
    (α : V →ₗ[K] K) (v : V) (hv : α v = 1)
    (U : Submodule K W) (hU : ∀ x y, α x = 0 → α y = 0 → β x y ∈ U) :
    let q := Module.finrank K W - Module.finrank K U
    ∃ a : Fin q → Module.Dual K W, LinearIndependent K a ∧
      ∀ i x y, a i (β x y) = α x * a i (β v y) - α y * a i (β v x) := by
  classical
  let q := Module.finrank K W - Module.finrank K U
  have hdim : Module.finrank K U.dualAnnihilator = q := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    omega
  let : Module.Free K ↥U.dualAnnihilator :=
    Module.Free.of_basis (Module.Basis.ofVectorSpace K ↥U.dualAnnihilator)
  let b : Module.Basis (Fin q) K U.dualAnnihilator :=
    Module.finBasisOfFinrankEq K U.dualAnnihilator hdim
  clear_value b
  let a (i : Fin q) := (b i).val
  refine ⟨a, ?_, ?_⟩
  · exact independent_basis_inclusion U.dualAnnihilator b
  · intro i x y
    have hAlt : (scalarLeadingForm β (a i)).IsAlt := fun z => by
      change a i (β z z) = 0
      rw [halt, map_zero]
    exact alternating_eq_wedge_of_vanish_on_hyperplane α _ hAlt v hv
      (fun x y hx hy => (Submodule.mem_dualAnnihilator _).mp (b i).property _ (hU x y hx hy)) x y

end Erdos1160.Higman
