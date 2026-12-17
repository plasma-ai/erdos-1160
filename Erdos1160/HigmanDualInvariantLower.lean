module

public import Erdos1160.HigmanQuadraticConvolution

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- An invariant subspace of the dual displacement annihilates an invariant
kernel with the prescribed quotient dimension. -/
theorem card_invariantDualSubspace_le_quadraticKernel (d k : ℕ)
    (A : AddAut (Fin d → ZMod 2)) :
    let T := (quadraticCoordinateEquiv A).toLinearMap - LinearMap.id
    Nat.card (InvariantSubspace T.dualMap k) ≤ Nat.card (InvariantQuadraticKernel d k A) := by
  classical
  let V := Idx d → ZMod 2
  let V' := Module.Dual (ZMod 2) V
  let P := quadraticCoordinateEquiv A
  let T := P.toLinearMap - LinearMap.id
  let e (S : InvariantSubspace T.dualMap k) : InvariantQuadraticKernel d k A := by
    let N := S.val.dualCoannihilator
    refine ⟨N, ?_, ?_⟩
    · have h : N.map P.toLinearMap ≤ N := by
        rintro _ ⟨x, hx, rfl⟩
        change x ∈ S.val.dualCoannihilator at hx
        change P x ∈ S.val.dualCoannihilator
        rw [Submodule.mem_dualCoannihilator] at hx ⊢
        intro f hf
        have hT : T.dualMap f ∈ S.val := S.property.2 ⟨f, hf, rfl⟩
        have hz := hx (T.dualMap f) hT
        change f (P x - x) = 0 at hz
        simpa only [map_sub, hx f hf, sub_zero] using hz
      exact Submodule.eq_of_le_of_finrank_le h (P.finrank_map_eq N).ge
    · apply Nonempty.intro
      apply LinearEquiv.ofFinrankEq
      have hN := N.finrank_quotient_add_finrank
      have hS := Subspace.finrank_add_finrank_dualCoannihilator_eq S.val
      change _ + Module.finrank (ZMod 2) N = _ at hS
      rw [S.property.1] at hS
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
  let : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun N : Submodule (ZMod 2) V => (N : Set V))
      SetLike.coe_injective
  have he : Function.Injective e := by
    intro S S' h
    have hN : S.val.dualCoannihilator = S'.val.dualCoannihilator :=
      congrArg Subtype.val h
    have hS := congrArg Submodule.dualAnnihilator hN
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq,
      Subspace.dualCoannihilator_dualAnnihilator_eq] at hS
    exact Subtype.ext hS
  exact Nat.card_le_card_of_injective e he

section Nullity

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- A subspace of the kernel is an invariant subspace of the same dimension. -/
def kernelSubspaceInvariantEmbedding (T : V →ₗ[ZMod 2] V) (m : ℕ) :
    DimSubspace T.ker m ↪ InvariantSubspace T m where
  toFun S := ⟨S.val.map T.ker.subtype,
    (Submodule.finrank_map_subtype_eq _ _).trans S.property, by
      rintro _ ⟨x, hx, rfl⟩
      rw [LinearMap.mem_ker.mp (Submodule.map_subtype_le T.ker S.val hx)]
      exact Submodule.zero_mem _⟩
  inj' := fun _ _ h => Subtype.ext <|
    Submodule.map_injective_of_injective T.ker.subtype_injective (congrArg Subtype.val h)

/-- The kernel alone gives a Gaussian lower bound for the number of invariant subspaces. -/
theorem card_invariantSubspace_ge_gaussCard_nullity [Module.Finite (ZMod 2) V] [Finite V]
    (T : V →ₗ[ZMod 2] V) (m : ℕ) :
    gaussCard (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T.range) m ≤
      Nat.card (InvariantSubspace T m) := by
  let : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun U : Submodule (ZMod 2) V => (U : Set V)) SetLike.coe_injective
  have h := Nat.card_le_card_of_injective (kernelSubspaceInvariantEmbedding T m)
    (kernelSubspaceInvariantEmbedding T m).injective
  rw [card_dimSubspace_eq_gaussCard] at h
  have hk : Module.finrank (ZMod 2) T.ker =
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T.range := by
    have := T.finrank_range_add_finrank_ker
    omega
  rwa [hk] at h

end Nullity

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_invariantDualSubspace_le_quadraticKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_invariantDualSubspace_le_quadraticKernel

/-- info: 'Erdos1160.Higman.card_invariantSubspace_ge_gaussCard_nullity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_invariantSubspace_ge_gaussCard_nullity
