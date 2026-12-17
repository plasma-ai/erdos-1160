module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]

/-- The subspaces of dimension `m` preserved by the endomorphism `T`. -/
abbrev InvariantSubspace (T : V →ₗ[K] V) (m : ℕ) :=
  {N : Submodule K V // Module.finrank K N = m ∧ N.map T ≤ N}

/-- The invariant subspaces whose intersection with the image of `T` is `W`. -/
abbrev InvariantSubspaceFibre (T : V →ₗ[K] V) (m : ℕ) (W : Submodule K V) :=
  {N : InvariantSubspace T m // N.val ⊓ T.range = W}

private theorem finrank_map_mkQ_of_le (W N : Submodule K V) (hWN : W ≤ N) :
    Module.finrank K (N.map W.mkQ) + Module.finrank K W = Module.finrank K N := by
  have h := (W.mkQ.domRestrict N).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
    (Submodule.comapSubtypeEquivOfLe hWN).finrank_eq] at h
  exact h

/-- The kernel dimension after quotienting by an invariant subspace of the image. -/
theorem finrank_ker_mapQ_self (T : V →ₗ[K] V) (W : Submodule K V)
    (hWI : W ≤ T.range) (hW : W ≤ W.comap T) :
    Module.finrank K (W.mapQ W T hW).ker =
      Module.finrank K V - Module.finrank K T.range := by
  have h := (W.mapQ W T hW).finrank_range_add_finrank_ker
  rw [Submodule.range_mapQ] at h
  have h₁ := finrank_map_mkQ_of_le W T.range hWI
  have h₂ := W.finrank_quotient_add_finrank
  omega

omit [Module.Finite K V] in
theorem le_comap_of_invariantSubspaceFibre {T : V →ₗ[K] V} {m : ℕ}
    {W : Submodule K V} (N : InvariantSubspaceFibre T m W) :
    N.val.val ≤ W.comap T := by
  intro x hx
  change T x ∈ W
  rw [← N.property]
  exact ⟨N.val.property.2 ⟨x, hx, rfl⟩, ⟨x, rfl⟩⟩

omit [Module.Finite K V] in
/-- A nonempty intersection fibre is indexed by an invariant subspace. -/
theorem invariantSubspaceFibre_le_comap {T : V →ₗ[K] V} {m : ℕ}
    {W : Submodule K V} (N : InvariantSubspaceFibre T m W) :
    W ≤ W.comap T := by
  exact N.property.ge.trans (inf_le_left.trans (le_comap_of_invariantSubspaceFibre N))

/-- The quotient of an invariant subspace by its intersection with the image of
`T` lies in the kernel of the induced endomorphism and determines the subspace. -/
def invariantSubspaceFibreEmbedding (T : V →ₗ[K] V) (m : ℕ) (W : Submodule K V)
    (hW : W ≤ W.comap T) :
    InvariantSubspaceFibre T m W ↪
      {S : Submodule K (W.mapQ W T hW).ker //
        Module.finrank K S = m - Module.finrank K W} := by
  let F := W.mapQ W T hW
  have hWN (N : InvariantSubspaceFibre T m W) : W ≤ N.val.val :=
    N.property.ge.trans inf_le_left
  have hnk (N : InvariantSubspaceFibre T m W) : N.val.val.map W.mkQ ≤ F.ker := by
    rw [Submodule.ker_mapQ]
    exact Submodule.map_mono (le_comap_of_invariantSubspaceFibre N)
  let f (N : InvariantSubspaceFibre T m W) :
      {S : Submodule K F.ker // Module.finrank K S = m - Module.finrank K W} :=
    ⟨(N.val.val.map W.mkQ).comap F.ker.subtype, by
      rw [(Submodule.comapSubtypeEquivOfLe (hnk N)).finrank_eq]
      have h := finrank_map_mkQ_of_le W N.val.val (hWN N)
      rw [N.val.property.1] at h
      omega⟩
  refine ⟨f, ?_⟩
  intro N N' h
  have h₁ := congrArg (fun S => S.val.map F.ker.subtype) h
  change ((N.val.val.map W.mkQ).comap F.ker.subtype).map F.ker.subtype =
    ((N'.val.val.map W.mkQ).comap F.ker.subtype).map F.ker.subtype at h₁
  rw [Submodule.map_comap_subtype, Submodule.map_comap_subtype,
    inf_eq_right.mpr (hnk N), inf_eq_right.mpr (hnk N')] at h₁
  have h₂ := congrArg (Submodule.comap W.mkQ) h₁
  rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ,
    sup_eq_right.mpr (hWN N), sup_eq_right.mpr (hWN N')] at h₂
  exact Subtype.ext (Subtype.ext h₂)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_ker_mapQ_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_ker_mapQ_self

/-- info: 'Erdos1160.Higman.invariantSubspaceFibreEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.invariantSubspaceFibreEmbedding
