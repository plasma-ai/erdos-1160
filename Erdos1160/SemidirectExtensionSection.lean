module

public import Erdos1160.GroupExtensionCount
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Group

/-!
# Kernel coordinates over a split quotient

A homomorphic lift of the normal factor and normalizing lifts of the
complement give sections whose kernel corrections depend only on the
complement coordinates.
-/

@[expose] public section

namespace GroupExtension

variable {N E H T : Type*} [Group N] [Group E] [Group H] [Group T]
variable {φ : T →* MulAut H} {S : GroupExtension N E (H ⋊[φ] T)}

/-- Lifts over the two factors of a semidirect quotient. -/
structure SemidirectSection (S : GroupExtension N E (H ⋊[φ] T)) where
  normalLift : H →* E
  normalLift_rightHom (h : H) : S.rightHom (normalLift h) = SemidirectProduct.inl h
  complementLift : T → E
  complementLift_rightHom (t : T) : S.rightHom (complementLift t) = SemidirectProduct.inr t
  complementLift_one : complementLift 1 = 1
  commute (t : T) (h : H) : complementLift t * normalLift h =
    normalLift (φ t h) * complementLift t

namespace SemidirectSection

/-- Use the normal factor first and the complement second. -/
def toSection (D : S.SemidirectSection) : S.Section where
  toFun q := D.normalLift q.left * D.complementLift q.right
  rightInverse_rightHom q := by
    rw [map_mul, D.normalLift_rightHom, D.complementLift_rightHom,
      SemidirectProduct.inl_left_mul_inr_right]

@[simp]
theorem section_one (D : S.SemidirectSection) : D.toSection 1 = 1 := by
  simp [toSection, D.complementLift_one]

@[simp]
theorem section_inr (D : S.SemidirectSection) (t : T) :
    D.toSection (SemidirectProduct.inr t) = D.complementLift t := by
  simp [toSection]

private theorem inl_kernelCoordinate_eq (s : S.Section) (u : E) :
    S.inl (s.kernelCoordinate u) = u * (s (S.rightHom u))⁻¹ := by
  apply Function.invFun_eq
  rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  simp

/-- Right multiplication by a lifted normal-factor element produces no
kernel correction. -/
theorem kernelCoordinate_mul_normalLift (D : S.SemidirectSection) (q : H ⋊[φ] T) (h : H) :
    D.toSection.kernelCoordinate (D.toSection q * D.normalLift h) = 1 := by
  have hmul : D.toSection q * D.normalLift h = D.toSection (q * SemidirectProduct.inl h) := by
    change (D.normalLift q.left * D.complementLift q.right) * D.normalLift h =
      D.normalLift (q.left * φ q.right h) * D.complementLift (q.right * 1)
    rw [mul_assoc, D.commute, map_mul, mul_one, mul_assoc]
  apply S.inl_injective
  rw [hmul, inl_kernelCoordinate_eq, D.toSection.rightHom_section, mul_inv_cancel, map_one]

/-- A complement lift has the same transition data at every normal-factor
coordinate, up to conjugation by the lift of that coordinate. -/
theorem kernelCoordinate_mul_complement_lift (D : S.SemidirectSection) (q : H ⋊[φ] T)
    (t : T) (x : E) (hx : S.rightHom x = SemidirectProduct.inr t) :
    D.toSection.kernelCoordinate (D.toSection q * x) =
      S.conjAct (D.normalLift q.left)
        (D.toSection.kernelCoordinate (D.toSection (SemidirectProduct.inr q.right) * x)) := by
  apply S.inl_injective
  rw [inl_kernelCoordinate_eq, S.inl_conjAct_comm, inl_kernelCoordinate_eq]
  simp only [map_mul S.rightHom, D.toSection.rightHom_section, hx]
  have hq : (q * SemidirectProduct.inr t).left = q.left := by simp
  have ht : SemidirectProduct.inr q.right *
      SemidirectProduct.inr t = (SemidirectProduct.inr (q.right * t) : H ⋊[φ] T) := by rw [map_mul]
  rw [ht, D.section_inr, D.section_inr]
  change (D.normalLift q.left * D.complementLift q.right) * x *
      (D.normalLift (q * SemidirectProduct.inr t).left *
        D.complementLift (q.right * t))⁻¹ = _
  rw [hq]
  group

end SemidirectSection

end GroupExtension

/-- info: 'GroupExtension.SemidirectSection.kernelCoordinate_mul_normalLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.SemidirectSection.kernelCoordinate_mul_normalLift

/-- info: 'GroupExtension.SemidirectSection.kernelCoordinate_mul_complement_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.SemidirectSection.kernelCoordinate_mul_complement_lift
