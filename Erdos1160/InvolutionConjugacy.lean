module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Linear involutions over a field where two is invertible

The fixed and negated subspaces of an involution are complementary.
Their dimensions determine its linear conjugacy class.
-/

@[expose] public section

open Module

namespace Erdos1160

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The two eigenspaces of an involution give a direct sum when two is invertible. -/
theorem isCompl_eigenspaces_of_involutive (h₂ : (2 : K) ≠ 0)
    {A : V ≃ₗ[K] V} (hA : Function.Involutive A) :
    IsCompl (End.eigenspace A.toLinearMap 1) (End.eigenspace A.toLinearMap (-1)) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · intro x hx hy
    have hx' : A x = x := by simpa using Module.End.mem_eigenspace_iff.mp hx
    have hy' : A x = -x := by simpa using Module.End.mem_eigenspace_iff.mp hy
    have hz : (2 : K) • x = 0 := calc
      _ = x + x := two_smul K x
      _ = -x + x := congrArg (fun z => z + x) (hx'.symm.trans hy')
      _ = 0 := neg_add_cancel x
    exact (smul_eq_zero.mp hz).resolve_left h₂
  · intro x _
    have hplus : x + A x ∈ End.eigenspace A.toLinearMap 1 := by
      rw [Module.End.mem_eigenspace_iff]
      change A (x + A x) = (1 : K) • (x + A x)
      rw [map_add, hA, one_smul, add_comm]
    have hminus : x - A x ∈ End.eigenspace A.toLinearMap (-1) := by
      rw [Module.End.mem_eigenspace_iff]
      change A (x - A x) = (-1 : K) • (x - A x)
      rw [map_sub, hA, neg_one_smul, neg_sub]
    have hsum := Submodule.add_mem_sup hplus hminus
    have hsum' : (x + A x) + (x - A x) = (2 : K) • x := by
      rw [two_smul]
      abel
    have hmem := (End.eigenspace A.toLinearMap 1 ⊔ End.eigenspace A.toLinearMap (-1)).smul_mem
      (2 : K)⁻¹ (hsum' ▸ hsum)
    rwa [smul_smul, inv_mul_cancel₀ h₂, one_smul] at hmem

private theorem apply_prodEquivOfIsCompl_eigenspaces {A : V ≃ₗ[K] V}
    (h : IsCompl (End.eigenspace A.toLinearMap 1) (End.eigenspace A.toLinearMap (-1)))
    (xy : End.eigenspace A.toLinearMap 1 × End.eigenspace A.toLinearMap (-1)) :
    A (Submodule.prodEquivOfIsCompl _ _ h xy) =
      Submodule.prodEquivOfIsCompl _ _ h (xy.1, -xy.2) := by
  have h₁ : A xy.1 = (xy.1 : V) := by
    simpa using End.mem_eigenspace_iff.mp xy.1.property
  have h₂ : A xy.2 = -(xy.2 : V) := by
    simpa using End.mem_eigenspace_iff.mp xy.2.property
  change A ((xy.1 : V) + (xy.2 : V)) = (xy.1 : V) + -(xy.2 : V)
  rw [map_add, h₁, h₂]

/-- Involutions with fixed subspaces of the same dimension are linearly conjugate. -/
theorem exists_intertwiner_of_involutive_of_finrank_fixed_eq [FiniteDimensional K V]
    (h₂ : (2 : K) ≠ 0) {A B : V ≃ₗ[K] V}
    (hA : Function.Involutive A) (hB : Function.Involutive B)
    (h : finrank K (End.eigenspace A.toLinearMap 1) = finrank K (End.eigenspace B.toLinearMap 1)) :
    ∃ e : V ≃ₗ[K] V, ∀ v, e (A v) = B (e v) := by
  let a := Submodule.prodEquivOfIsCompl _ _ (isCompl_eigenspaces_of_involutive h₂ hA)
  let b := Submodule.prodEquivOfIsCompl _ _ (isCompl_eigenspaces_of_involutive h₂ hB)
  have ha := a.finrank_eq
  have hb := b.finrank_eq
  rw [finrank_prod] at ha hb
  have h' : finrank K (End.eigenspace A.toLinearMap (-1)) =
      finrank K (End.eigenspace B.toLinearMap (-1)) := by omega
  let u := LinearEquiv.ofFinrankEq _ _ h
  let v := LinearEquiv.ofFinrankEq _ _ h'
  let w := LinearEquiv.prodCongr u v
  let e := a.symm ≪≫ₗ w ≪≫ₗ b
  refine ⟨e, ?_⟩
  intro x
  obtain ⟨⟨y, z⟩, rfl⟩ := a.surjective x
  have ha_apply : A (a (y, z)) = a (y, -z) := apply_prodEquivOfIsCompl_eigenspaces _ _
  have hb_apply : B (b (u y, v z)) = b (u y, -v z) := apply_prodEquivOfIsCompl_eigenspaces _ _
  rw [ha_apply]
  simp [e, w, hb_apply]

end Erdos1160

/-- info: 'Erdos1160.exists_intertwiner_of_involutive_of_finrank_fixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_intertwiner_of_involutive_of_finrank_fixed_eq
