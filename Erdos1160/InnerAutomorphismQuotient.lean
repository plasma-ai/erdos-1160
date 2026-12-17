module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The quotient by inner automorphisms

Conjugating an inner automorphism by any automorphism gives the inner
automorphism of the image of its conjugating element.
-/

@[expose] public section

namespace Erdos1160

instance innerAutomorphismRange_normal (N : Type*) [Group N] :
    (MulAut.conj : N →* MulAut N).range.Normal where
  conj_mem := by
    rintro _ ⟨x, rfl⟩ a
    refine ⟨a x, ?_⟩
    apply MulEquiv.ext
    intro y
    change a x * y * (a x)⁻¹ = a (x * a.symm y * x⁻¹)
    rw [map_mul, map_mul, map_inv, a.apply_symm_apply]

end Erdos1160

/-- info: 'Erdos1160.innerAutomorphismRange_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.innerAutomorphismRange_normal
