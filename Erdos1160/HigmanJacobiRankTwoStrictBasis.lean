module

public import Erdos1160.HigmanJacobiRank
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Projection

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Module

local notation "𝔽₂" => ZMod 2

private theorem exists_basis_prefix {X : Type*} [AddCommGroup X] [Module 𝔽₂ X]
    [FiniteDimensional 𝔽₂ X] {m n : ℕ} (v : Fin m → X)
    (hv : LinearIndependent 𝔽₂ v) (hn : finrank 𝔽₂ X = n) :
    ∃ (hm : m ≤ n) (b : Basis (Fin n) 𝔽₂ X), ∀ i, b (Fin.castLE hm i) = v i := by
  classical
  let J := Basis.sumExtendIndex hv
  let b : Basis (Fin m ⊕ J) 𝔽₂ X := Basis.sumExtend hv
  let : Finite (Fin m ⊕ J) := Module.Finite.finite_basis b
  let : Finite J := Finite.of_injective (Sum.inr : J → Fin m ⊕ J) Sum.inr_injective
  let : Fintype J := Fintype.ofFinite J
  have he : m + Fintype.card J = n := by
    simpa only [hn, Fintype.card_sum, Fintype.card_fin] using (finrank_eq_card_basis b).symm
  have hm : m ≤ n := by omega
  let e : (Fin m ⊕ J) ≃ Fin n := (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin J)).trans
    (finSumFinEquiv.trans (finCongr he))
  refine ⟨hm, b.reindex e, fun i => ?_⟩
  have hey : e.symm (Fin.castLE hm i) = Sum.inl i := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [e, finSumFinEquiv_apply_left]
  rw [Basis.reindex_apply, hey]
  change Basis.sumExtend hv (Sum.inl i) = v i
  simp [Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
  rfl

private theorem exists_rankTwo_basis_first {X : Type*} [AddCommGroup X] [Module 𝔽₂ X]
    [FiniteDimensional 𝔽₂ X] (x : X) (hx : x ≠ 0) (hn : finrank 𝔽₂ X = 2) :
    ∃ b : Basis (Fin 2) 𝔽₂ X, b 0 = x := by
  let v : Fin 1 → X := fun _ => x
  have hv : LinearIndependent 𝔽₂ v := LinearIndependent.of_subsingleton (0 : Fin 1) hx
  obtain ⟨_, b, hb⟩ := exists_basis_prefix (X := X) (m := 1) (n := 2) v hv hn
  exact ⟨b, hb 0⟩

private theorem exists_rankTwo_strict_ambient_basis {X : Type*}
    [AddCommGroup X] [Module 𝔽₂ X] [FiniteDimensional 𝔽₂ X] (S : Submodule 𝔽₂ X)
    (τ : X) (hτ : τ ≠ 0) {k : ℕ} (hk : finrank 𝔽₂ X = k) (hr : finrank 𝔽₂ S = 2) :
    ∃ (hk₂ : 2 ≤ k) (bR : Basis (Fin 2) 𝔽₂ S)
      (bD : Basis (Fin k) 𝔽₂ X) (j : Fin k),
      (j.val = 0 ∨ j.val = 2) ∧ bD j = τ ∧
      ∀ i : Fin 2, bD (Fin.castLE hk₂ i) = (bR i : X) := by
  by_cases ht : τ ∈ S
  · let x : S := ⟨τ, ht⟩
    have hx : x ≠ 0 := by
      intro h
      have hz : τ = 0 := congrArg (fun y : S => (y : X)) h
      exact hτ hz
    obtain ⟨bR, hbR⟩ := exists_rankTwo_basis_first (X := ↥S) x hx hr
    let a : Fin 2 → X := fun i => bR i
    have ha : LinearIndependent 𝔽₂ a :=
      bR.linearIndependent.map' S.subtype S.ker_subtype
    obtain ⟨hk₂, bD, hbD⟩ :=
      exists_basis_prefix (X := X) (m := 2) (n := k) a ha hk
    refine ⟨hk₂, bR, bD, Fin.castLE hk₂ 0, Or.inl rfl, ?_, hbD⟩
    rw [hbD]
    exact congrArg (fun x : S => (x : X)) hbR
  · let bR := finBasisOfFinrankEq 𝔽₂ S hr
    let a : Fin 2 → X := fun i => bR i
    have ha : LinearIndependent 𝔽₂ a :=
      bR.linearIndependent.map' S.subtype S.ker_subtype
    have ht' : τ ∉ Submodule.span 𝔽₂ (Set.range a) := by
      apply mt _ ht
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact (bR i).property
    obtain ⟨hk₃, bD, hbD⟩ :=
      exists_basis_prefix (X := X) (m := 3) (n := k) (Fin.snoc a τ) (ha.finSnoc ht') hk
    have hk₂ : 2 ≤ k := by omega
    refine ⟨hk₂, bR, bD, Fin.castLE hk₃ (Fin.last 2), Or.inr rfl, ?_, ?_⟩
    · rw [hbD, Fin.snoc_last]
    · intro i
      rw [show Fin.castLE hk₂ i = Fin.castLE hk₃ i.castSucc by rfl, hbD, Fin.snoc_castSucc]

variable {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V]
  [AddCommGroup W] [Module 𝔽₂ W] [FiniteDimensional 𝔽₂ V] [FiniteDimensional 𝔽₂ W]

/-- A nonzero functional can occupy the first active coordinate of a rank-two diagonal chart
when it belongs to the range, or coordinate two when it lies outside the range. -/
theorem exists_diagonal_rankTwo_bases_for_strictFunctional
    (f : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂) (τ : W →ₗ[𝔽₂] 𝔽₂) (hτ : τ ≠ 0) {d k : ℕ}
    (hd : finrank 𝔽₂ V = d) (hk : finrank 𝔽₂ W = k) (hr : finrank 𝔽₂ f.range = 2) :
    ∃ (hk₂ : 2 ≤ k) (bV : Basis (Fin d) 𝔽₂ V) (eW : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂)) (j : Fin k),
      2 ≤ d ∧ (j.val = 0 ∨ j.val = 2) ∧ (∀ w, τ w = eW w j) ∧
        ∀ i w, f (bV i) w = diagonalCommutatorPairing hk₂ i (eW w) := by
  have hkDual : finrank 𝔽₂ (Dual 𝔽₂ W) = k := (Subspace.dual_finrank_eq).trans hk
  obtain ⟨hk₂, bR, bD, j, hj, hτD, hD⟩ := exists_rankTwo_strict_ambient_basis f.range τ hτ hkDual hr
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
  let gEquiv := LinearEquiv.ofBijective g hg
  let bU := bR.map gEquiv.symm
  let s := finrank 𝔽₂ f.ker
  have hdSum : 2 + s = d := by
    simpa only [finrank_prod, gEquiv.finrank_eq, hr, hd, s] using
      (U.prodEquivOfIsCompl f.ker hU.symm).finrank_eq
  have hd₂ : 2 ≤ d := by omega
  let e : (Fin 2 ⊕ Fin s) ≃ Fin d := finSumFinEquiv.trans (finCongr hdSum)
  let bV : Basis (Fin d) 𝔽₂ V :=
    ((bU.prod (finBasis 𝔽₂ f.ker)).map (U.prodEquivOfIsCompl f.ker hU.symm)).reindex e
  let eW := (Module.evalEquiv 𝔽₂ W).trans bD.dualBasis.equivFun
  have heW (w : W) (l : Fin k) : eW w l = bD l w := by
    unfold eW
    rw [LinearEquiv.trans_apply, Basis.dualBasis_equivFun, Module.evalEquiv_apply, Dual.eval_apply]
  refine ⟨hk₂, bV, eW, j, hd₂, hj, fun w => ?_, fun i w => ?_⟩
  · rw [heW, hτD]
  by_cases hi : i.val < 2
  · let a : Fin 2 := ⟨i.val, hi⟩
    have hea : e.symm i = Sum.inl a := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp [e, a, finSumFinEquiv_apply_left]
    have hb : bV i = (bU a : V) := by simp [bV, Basis.reindex_apply, hea]
    rw [hb, diagonalCommutatorPairing, dite_eq_left hi, LinearMap.proj_apply, heW]
    change f (bU a : V) w = bD (Fin.castLE hk₂ a) w
    rw [hD]
    exact congrArg (fun z : f.range => z.val w) (gEquiv.apply_symm_apply (bR a))
  · let a : Fin s := ⟨i.val - 2, by have := i.isLt; omega⟩
    have hea : e.symm i = Sum.inr a := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [e, Equiv.trans_apply, finCongr_apply, finSumFinEquiv_apply_right]
      change i.val = 2 + (i.val - 2)
      omega
    have hb : bV i ∈ f.ker := by simp [bV, Basis.reindex_apply, hea]
    simp only [diagonalCommutatorPairing, dite_eq_right hi, LinearMap.mem_ker.mp hb, LinearMap.zero_apply]

end Erdos1160.Higman
