module

public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Splitting an extension by a kernel-inverting automorphism

When the automorphism induces the identity on the quotient, its fixed
subgroup meets each quotient fibre in exactly one element.
-/

@[expose] public section

namespace GroupExtension

variable {N E E' P : Type*} [Group N] [Group E] [Group E'] [Group P]

/-- A kernel-inverting automorphism over the identity splits an extension
whose kernel elements all have cube one. -/
theorem nonempty_splitting_of_inversion_on_kernel (S : GroupExtension N E P)
    (e : MulAut E) (hCube : ∀ n : N, n ^ 3 = 1)
    (hQuotient : ∀ x : E, S.rightHom (e x) = S.rightHom x)
    (hKernel : ∀ n : N, e (S.inl n) = S.inl n⁻¹) : Nonempty S.Splitting := by
  have hCubeMul (n : N) : n * n * n = 1 := by
    simpa only [pow_succ, pow_zero, one_mul] using hCube n
  let F := e.toMonoidHom.eqLocus (MonoidHom.id E)
  let f := S.rightHom.comp F.subtype
  have hInjective : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (by
    apply bot_unique
    intro x hx
    have hxRange : (x : E) ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
      exact hx
    obtain ⟨n, hn⟩ := hxRange
    have hxFixed : e (x : E) = x := x.property
    have hnInv : n⁻¹ = n := S.inl_injective (by rw [← hKernel, hn, hxFixed])
    have hnSquare : n * n = 1 := calc
      _ = n⁻¹ * n := congrArg (· * n) hnInv.symm
      _ = 1 := inv_mul_cancel n
    have hnOne : n = 1 := calc
      _ = n * n * n := by rw [hnSquare, one_mul]
      _ = 1 := hCubeMul n
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    change (x : E) = 1
    rw [← hn, hnOne, map_one])
  have hSurjective : Function.Surjective f := by
    intro q
    obtain ⟨x, hx⟩ := S.rightHom_surjective q
    have hDifference : e x * x⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hQuotient,
        mul_inv_cancel]
    obtain ⟨n, hn⟩ := hDifference
    have he : e x = S.inl n * x := by rw [hn, inv_mul_cancel_right]
    have hnSquare : n * n = n⁻¹ := eq_inv_of_mul_eq_one_left (hCubeMul n)
    have hFixed : e (S.inl n⁻¹ * x) = S.inl n⁻¹ * x := by
      rw [map_mul, hKernel, inv_inv, he, ← mul_assoc, ← map_mul, hnSquare]
    refine ⟨⟨S.inl n⁻¹ * x, hFixed⟩, ?_⟩
    change S.rightHom (S.inl n⁻¹ * x) = q
    rw [map_mul, S.rightHom_inl, one_mul, hx]
  let u := MulEquiv.ofBijective f ⟨hInjective, hSurjective⟩
  refine ⟨⟨F.subtype.comp u.symm.toMonoidHom, ?_⟩⟩
  intro q
  change u (u.symm q) = q
  exact u.apply_symm_apply q

/-- Two splittings with the same induced action give equivalent extensions. -/
theorem nonempty_equiv_of_splittings_of_conjAct_eq {S : GroupExtension N E P}
    {T : GroupExtension N E' P} (s : S.Splitting) (t : T.Splitting)
    (hAction : s.conjAct = t.conjAct) : Nonempty (S.Equiv T) := by
  have e : (SemidirectProduct.toGroupExtension s.conjAct).Equiv T :=
    hAction.symm ▸ t.semidirectProductToGroupExtensionEquiv
  exact ⟨s.semidirectProductToGroupExtensionEquiv.symm.trans e⟩

/--
info: 'GroupExtension.nonempty_splitting_of_inversion_on_kernel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_splitting_of_inversion_on_kernel

/--
info: 'GroupExtension.nonempty_equiv_of_splittings_of_conjAct_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_equiv_of_splittings_of_conjAct_eq

end GroupExtension
