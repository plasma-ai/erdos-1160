module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The subgroup of an abelian group consisting of elements killed by two. -/
def binaryOmega (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (nsmulAddMonoidHom 2 : A →+ A).ker

@[simp]
theorem mem_binaryOmega {A : Type*} [AddCommGroup A] {x : A} :
    x ∈ binaryOmega A ↔ (2 : ℕ) • x = 0 := Iff.rfl

theorem binaryOmega_two_nsmul_eq_zero {A : Type*} [AddCommGroup A] (x : binaryOmega A) :
    (2 : ℕ) • x = 0 := Subtype.ext (mem_binaryOmega.mp x.property)

/-- A distinguished nonzero vector in an elementary abelian group admits a binary
functional taking value one on it. -/
theorem exists_addHom_eval_eq_one_of_two_nsmul_eq_zero {A : Type*} [AddCommGroup A]
    (hA : ∀ x : A, (2 : ℕ) • x = 0) {z : A} (hz : z ≠ 0) :
    ∃ f : A →+ ZMod 2, f z = 1 := by
  let : Module (ZMod 2) A := AddCommGroup.zmodModule hA
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hz
  exact ⟨f.toAddMonoidHom, hf⟩

/-- A distinguished nonzero element of the subgroup killed by two admits a binary
functional taking value one on it. -/
theorem exists_binaryOmega_addHom_eval_eq_one {A : Type*} [AddCommGroup A]
    {z : binaryOmega A} (hz : z ≠ 0) :
    ∃ f : binaryOmega A →+ ZMod 2, f z = 1 :=
  exists_addHom_eval_eq_one_of_two_nsmul_eq_zero binaryOmega_two_nsmul_eq_zero hz

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_binaryOmega_addHom_eval_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_binaryOmega_addHom_eval_eq_one
