module

public import Erdos1160.InvolutionCharacterCongruence

import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Joint determinant and trace identities for a finite order element -/

@[expose] public section

open Finset LinearMap Module

namespace Erdos1160.CharacterRows

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem power_eigenbasis (f : End ℂ V) {q : ℕ} (hq : q ≠ 0) (hf : f ^ q = 1) :
    ∃ (B : Basis (Fin (finrank ℂ V)) ℂ V) (u : Fin (finrank ℂ V) → ℂ),
      ∀ i, f (B i) = u i • B i := by
  classical
  have hs : f.IsSemisimple := by
    have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    apply End.isSemisimple_of_squarefree_aeval_eq_zero
      (Polynomial.separable_X_pow_sub_C 1 hq' one_ne_zero).squarefree
    simp [hf]
  let S : Set V := {x | ∃ c : ℂ, f x = c • x}
  have hspan : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    rw [← hs.iSup_eigenspace_eq_top]
    exact iSup_le fun c x hx => Submodule.subset_span ⟨c, End.mem_eigenspace_iff.mp hx⟩
  obtain ⟨s, hsS, hsp, hi⟩ := exists_linearIndependent ℂ S
  let B := Basis.mk (v := fun i : s => i.val) hi (by
    rw [Subtype.range_coe, hsp, hspan])
  let : Fintype s := FiniteDimensional.fintypeBasisIndex B
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis B).symm
  have he (i : Fin (finrank ℂ V)) : B.reindex e i ∈ S := by
    rw [Basis.reindex_apply, Basis.mk_apply]
    exact hsS (e.symm i).property
  choose u hu using he
  exact ⟨B.reindex e, u, hu⟩

private theorem power_eigenvalues (f : End ℂ V) {q : ℕ} (hq : q ≠ 0) (hf : f ^ q = 1) :
    ∃ u : Fin (finrank ℂ V) → ℂ, (∀ i, u i ^ q = 1) ∧ f.det = ∏ i, u i ∧
      ∀ j : ℕ, trace ℂ V (f ^ j) = ∑ i, u i ^ j := by
  classical
  obtain ⟨B, u, hu⟩ := power_eigenbasis f hq hf
  have hpow (i) (j : ℕ) : (f ^ j) (B i) = u i ^ j • B i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', End.mul_apply, ih, map_smul, hu, smul_smul, pow_succ]
  have hM (j : ℕ) : toMatrix B B (f ^ j) = Matrix.diagonal (fun i => u i ^ j) := by
    ext i l
    rw [toMatrix_apply, hpow, map_smul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : i = l <;> simp [h, eq_comm]
  refine ⟨u, fun i => ?_, ?_, fun j => ?_⟩
  · apply smul_left_injective ℂ (B.ne_zero i)
    dsimp only
    rw [← hpow, hf, one_smul]
    rfl
  · have hm := hM 1
    simp only [pow_one] at hm
    rw [← det_toMatrix B, hm, Matrix.det_diagonal]
  · rw [trace_eq_matrix_trace ℂ B, hM, Matrix.trace_diagonal]

variable {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]

/-- In a nonsolvable simple group the determinant of a character is
trivial. The same eigenvalues give the trace of each power. -/
theorem character_eigenvalues (hns : ¬ Group.IsSolvable G) (χ : Irr G)
    (y : G) {q : ℕ} (hq : q ≠ 0) (hy : y ^ q = 1) :
    ∃ u : Fin χ.degreeNat → ℂ, (∀ i, u i ^ q = 1) ∧ ∏ i, u i = 1 ∧
      ∀ j : ℕ, χ (y ^ j) = ∑ i, u i ^ j := by
  classical
  obtain ⟨N, hN, hχ⟩ := χ.exists_simple'
  let ρ := Representation.ofModule' (k := ℂ) (G := G) N
  let δ : G →* ℂ := LinearMap.det.comp ρ
  have hk : δ.ker = ⊤ := by
    refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal δ.ker).resolve_left fun hb => ?_
    apply hns
    apply Group.isSolvable_of_comm
    intro x y
    apply (δ.ker_eq_bot_iff.mp hb)
    rw [map_mul, map_mul, mul_comm]
  have hdet : (ρ y).det = 1 := show y ∈ δ.ker from hk ▸ Subgroup.mem_top _
  have hρ (x : G) : χ x = trace ℂ N (ρ x) := by
    have h := congrArg (fun φ : ClassFunction G => φ x) hχ
    simpa [ρ, MonoidAlgebra.moduleCharacter_apply, MonoidAlgebra.ofModule'_eq_actionEnd] using h
  have hd : χ.degreeNat = finrank ℂ N := by
    have h := hρ 1
    rw [Irr.degreeNat_spec, map_one, trace_one] at h
    exact_mod_cast h
  rw [hd]
  obtain ⟨u, hu, he, ht⟩ := power_eigenvalues (ρ y) hq (by rw [← map_pow, hy, map_one])
  exact ⟨u, hu, he.symm.trans hdet, fun j => by rw [hρ, map_pow, ht]⟩

end Erdos1160.CharacterRows
