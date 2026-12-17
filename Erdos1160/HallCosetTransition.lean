module

public import Erdos1160.GroupExtensionCount

import all Erdos1160.GroupExtensionCount
import Mathlib.Tactic.Group

/-!
# Recovering section transitions from right coset representatives
-/

@[expose] public section

namespace GroupExtension.Section

variable {N E Q : Type*} [Group N] [Group E] [Group Q]
variable {S : GroupExtension N E Q}

/-- For a section equivariant under a subgroup lift, left multiplication
by that lift conjugates the kernel coordinate. -/
theorem kernelCoordinate_mul_left_of_subgroup_lift
    (s : S.Section) (H : Subgroup Q) (α : H →* E)
    (hα : ∀ h, S.rightHom (α h) = h.val)
    (hs : ∀ h : H, ∀ q : Q, s (h.val * q) = α h * s q)
    (h : H) (x : E) :
    s.kernelCoordinate (α h * x) = S.conjAct (α h) (s.kernelCoordinate x) := by
  apply S.inl_injective
  simp only [inl_kernelCoordinate, S.inl_conjAct_comm, map_mul, hα, hs, mul_inv_rev]
  group

/-- The generator transition at `h * q` follows from the transition at `q`
and the conjugation action of the lift of `h`. -/
theorem kernelCoordinate_mul_lift_left_coset
    (s : S.Section) (H : Subgroup Q) (α : H →* E)
    (hα : ∀ h, S.rightHom (α h) = h.val)
    (hs : ∀ h : H, ∀ q : Q, s (h.val * q) = α h * s q)
    (h : H) (q : Q) (g : E) :
    s.kernelCoordinate (s (h.val * q) * g) =
      S.conjAct (α h) (s.kernelCoordinate (s q * g)) := by
  rw [hs h q, mul_assoc]
  exact kernelCoordinate_mul_left_of_subgroup_lift s H α hα hs h (s q * g)

end GroupExtension.Section

/-- info: 'GroupExtension.Section.kernelCoordinate_mul_lift_left_coset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.Section.kernelCoordinate_mul_lift_left_coset
