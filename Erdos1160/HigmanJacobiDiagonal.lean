module

public import Erdos1160.HigmanJacobiRank
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Module

local notation "𝔽₂" => ZMod 2

variable {V : Type*} [AddCommGroup V] [Module 𝔽₂ V]

private noncomputable def complBasis {P Q : Submodule 𝔽₂ V} (h : IsCompl P Q)
    {r s d : ℕ} (hd : r + s = d) (bP : Basis (Fin r) 𝔽₂ P) (bQ : Basis (Fin s) 𝔽₂ Q) :
    Basis (Fin d) 𝔽₂ V :=
  ((bP.prod bQ).map (P.prodEquivOfIsCompl Q h)).reindex (finSumFinEquiv.trans (finCongr hd))

private theorem complBasis_apply_left {P Q : Submodule 𝔽₂ V} (h : IsCompl P Q)
    {r s d : ℕ} (hd : r + s = d) (bP : Basis (Fin r) 𝔽₂ P) (bQ : Basis (Fin s) 𝔽₂ Q)
    (i : Fin d) (hi : i.val < r) :
    complBasis h hd bP bQ i = bP ⟨i.val, hi⟩ := by
  have he : (finSumFinEquiv.trans (finCongr hd)).symm i = Sum.inl ⟨i.val, hi⟩ := by
    apply (finSumFinEquiv.trans (finCongr hd)).injective
    simp only [Equiv.apply_symm_apply, Equiv.trans_apply, finSumFinEquiv_apply_left]
    exact Fin.ext rfl
  unfold complBasis
  rw [Basis.reindex_apply, he]
  simp

private theorem complBasis_mem_right {P Q : Submodule 𝔽₂ V} (h : IsCompl P Q)
    {r s d : ℕ} (hd : r + s = d) (bP : Basis (Fin r) 𝔽₂ P) (bQ : Basis (Fin s) 𝔽₂ Q)
    (i : Fin d) (hi : r ≤ i.val) :
    complBasis h hd bP bQ i ∈ Q := by
  let j : Fin s := ⟨i.val - r, by omega⟩
  have he : (finSumFinEquiv.trans (finCongr hd)).symm i = Sum.inr j := by
    apply (finSumFinEquiv.trans (finCongr hd)).injective
    simp only [Equiv.apply_symm_apply, Equiv.trans_apply, finSumFinEquiv_apply_right]
    apply Fin.ext
    change i.val = r + (i.val - r)
    omega
  unfold complBasis
  rw [Basis.reindex_apply, he]
  simp

/-- A scalar binary bilinear map can be written with its first rank-many rows equal to the
corresponding coordinate functionals and all other rows zero. -/
theorem exists_diagonalCommutatorPairing_bases
    {W : Type*} [AddCommGroup W] [Module 𝔽₂ W] [FiniteDimensional 𝔽₂ V]
    [FiniteDimensional 𝔽₂ W] (f : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂)
    {d k : ℕ} (hd : finrank 𝔽₂ V = d) (hk : finrank 𝔽₂ W = k) :
    ∃ r ≤ d, ∃ hr : r ≤ k, r = finrank 𝔽₂ f.range ∧
      ∃ (bV : Basis (Fin d) 𝔽₂ V) (eW : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂)),
        ∀ (i : Fin d) (w : W), f (bV i) w = diagonalCommutatorPairing hr i (eW w) := by
  obtain ⟨U, hU⟩ := f.ker.exists_isCompl
  let g : U →ₗ[𝔽₂] f.range := f.rangeRestrict.comp U.subtype
  have hg : Function.Bijective g := by
    constructor
    · intro u v huv
      apply Subtype.ext
      exact (LinearMap.disjoint_ker_iff_injOn (f := f)).mp hU.symm.disjoint
        u.property v.property (congrArg Subtype.val huv)
    · intro y
      obtain ⟨x, hx⟩ := y.property
      obtain ⟨⟨u, z⟩, hu⟩ := (U.prodEquivOfIsCompl f.ker hU.symm).surjective x
      refine ⟨u, Subtype.ext ?_⟩
      change f (u : V) = y.val
      rw [← hx, ← hu, Submodule.coe_prodEquivOfIsCompl', map_add]
      simp [LinearMap.mem_ker.mp z.property]
  let gEquiv : U ≃ₗ[𝔽₂] f.range := LinearEquiv.ofBijective g hg
  let r := finrank 𝔽₂ U
  let s := finrank 𝔽₂ f.ker
  have hr : r = finrank 𝔽₂ f.range := gEquiv.finrank_eq
  have hV : r + s = d := by
    simpa only [finrank_prod, hd, r, s] using (U.prodEquivOfIsCompl f.ker hU.symm).finrank_eq
  let bU := finBasis 𝔽₂ U
  let bV := complBasis hU.symm hV bU (finBasis 𝔽₂ f.ker)
  have hDual : Module.Finite 𝔽₂ (W →ₗ[𝔽₂] 𝔽₂) :=
    (inferInstance : Module.Finite 𝔽₂ (Dual 𝔽₂ W))
  obtain ⟨T, hT⟩ := f.range.exists_isCompl
  have hTFree : Module.Free 𝔽₂ T := Module.Free.of_divisionRing 𝔽₂ T
  have hRFree : Module.Free 𝔽₂ f.range := Module.Free.of_divisionRing 𝔽₂ f.range
  let t := finrank 𝔽₂ T
  have hW : r + t = k := by
    have h := (f.range.prodEquivOfIsCompl T hT).finrank_eq
    change finrank 𝔽₂ (f.range × T) = finrank 𝔽₂ (Dual 𝔽₂ W) at h
    rw [finrank_prod, ← hr, Subspace.dual_finrank_eq, hk] at h
    exact h
  let bDual := complBasis hT hW (bU.map gEquiv) (finBasis 𝔽₂ T)
  let eW := (Module.evalEquiv 𝔽₂ W).trans bDual.dualBasis.equivFun
  have hrk : r ≤ k := by omega
  have heW (w : W) (j : Fin k) : eW w j = bDual j w := by
    unfold eW
    rw [LinearEquiv.trans_apply, Basis.dualBasis_equivFun, Module.evalEquiv_apply, Dual.eval_apply]
  refine ⟨r, by omega, hrk, hr, bV, eW, ?_⟩
  intro i w
  by_cases hi : i.val < r
  · simp only [diagonalCommutatorPairing, dite_eq_left hi, LinearMap.proj_apply]
    rw [heW, show bV i = (bU ⟨i.val, hi⟩ : V) from complBasis_apply_left hU.symm hV _ _ i hi]
    have hi' : (⟨i.val, hi.trans_le hrk⟩ : Fin k).val < r := hi
    rw [show bDual ⟨i.val, hi.trans_le hrk⟩ = gEquiv (bU ⟨i.val, hi⟩) by
      unfold bDual
      rw [complBasis_apply_left hT hW _ _ _ hi', Basis.map_apply]]
    rfl
  · rw [diagonalCommutatorPairing, dite_eq_right hi, LinearMap.zero_apply]
    have hb : bV i ∈ f.ker := complBasis_mem_right hU.symm hV _ _ i (Nat.le_of_not_gt hi)
    rw [LinearMap.mem_ker.mp hb, LinearMap.zero_apply]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_diagonalCommutatorPairing_bases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_diagonalCommutatorPairing_bases
