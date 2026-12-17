module

public import Erdos1160.BinaryAlternatingBasis
public import Erdos1160.HigmanJacobiDiagonal

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Module
open LinearMap (BilinForm)

local notation "𝔽₂" => ZMod 2

private noncomputable def splitBasis {X : Type*} [AddCommGroup X] [Module 𝔽₂ X]
    {P Q : Submodule 𝔽₂ X} (h : IsCompl P Q) {m n : ℕ}
    (bP : Basis (Fin m) 𝔽₂ P) (bQ : Basis (Fin n) 𝔽₂ Q) : Basis (Fin (m + n)) 𝔽₂ X :=
  ((bP.prod bQ).map (P.prodEquivOfIsCompl Q h)).reindex finSumFinEquiv

private theorem splitBasis_castAdd {X : Type*} [AddCommGroup X] [Module 𝔽₂ X]
    {P Q : Submodule 𝔽₂ X} (h : IsCompl P Q) {m n : ℕ}
    (bP : Basis (Fin m) 𝔽₂ P) (bQ : Basis (Fin n) 𝔽₂ Q) (i : Fin m) :
    splitBasis h bP bQ (i.castAdd n) = (bP i : X) := by
  simp [splitBasis, Basis.reindex_apply]

private theorem splitBasis_natAdd {X : Type*} [AddCommGroup X] [Module 𝔽₂ X]
    {P Q : Submodule 𝔽₂ X} (h : IsCompl P Q) {m n : ℕ}
    (bP : Basis (Fin m) 𝔽₂ P) (bQ : Basis (Fin n) 𝔽₂ Q) (i : Fin n) :
    splitBasis h bP bQ (i.natAdd m) = (bQ i : X) := by
  simp [splitBasis, Basis.reindex_apply]

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module 𝔽₂ V] [Module 𝔽₂ W]
  [FiniteDimensional 𝔽₂ V] [FiniteDimensional 𝔽₂ W]

private theorem finrank_compl_ker {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module 𝔽₂ X] [Module 𝔽₂ Y] [FiniteDimensional 𝔽₂ X] (f : X →ₗ[𝔽₂] Y)
    {P : Submodule 𝔽₂ X} (hP : IsCompl P f.ker) : finrank 𝔽₂ P = finrank 𝔽₂ f.range := by
  have hdim := Submodule.finrank_add_eq_of_isCompl hP
  have hrank := f.finrank_range_add_finrank_ker
  omega

omit [FiniteDimensional 𝔽₂ V] in
private theorem finrank_binary_functional_range (a : V →ₗ[𝔽₂] 𝔽₂) (ha : a ≠ 0) :
    finrank 𝔽₂ a.range = 1 := by
  have hex : ∃ x, a x ≠ 0 := by
    by_contra! h
    exact ha (LinearMap.ext fun x => h x)
  obtain ⟨x, hx⟩ := hex
  have hax : a x = 1 := ((show ∀ z : 𝔽₂, z = 0 ∨ z = 1 by decide) (a x)).resolve_left hx
  have hsurj (t : 𝔽₂) : ∃ y, a y = t := ⟨t • x, by simp [hax]⟩
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_self]

private theorem exists_rankTwo_complement_basis (ω : BilinForm 𝔽₂ W) (hω : ω.IsAlt)
    (hrank : finrank 𝔽₂ ω.range = 2) {P : Submodule 𝔽₂ W} (hP : IsCompl P ω.ker) :
    ∃ b : Basis (Fin 2) 𝔽₂ P, ∀ i j, ω (b i) (b j) = binaryAlternatingEntry 1 i.val j.val := by
  have hdim : finrank 𝔽₂ P = 2 := (finrank_compl_ker ω hP).trans hrank
  have hPalt : (ω.restrict P).IsAlt := fun x => hω.self_eq_zero x
  obtain ⟨r, hr, b, hform⟩ := exists_binaryAlternatingBasis 2 hdim (ω.restrict P) hPalt
  suffices hrone : r = 1 by exact ⟨b, hrone ▸ hform⟩
  by_contra! hn
  have hrzero : r = 0 := by omega
  have hzero : ω.restrict P = 0 := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change (ω.restrict P) (b i) (b j) = 0
    rw [hform, hrzero]
    simp [binaryAlternatingEntry]
  have hpker : P ≤ ω.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    obtain ⟨⟨y₁, y₂⟩, hy⟩ := (P.prodEquivOfIsCompl ω.ker hP).surjective y
    have hy' : (y₁ : W) + (y₂ : W) = y := hy
    have hxy₁ : ω x y₁ = 0 := congrArg (fun B : BilinForm 𝔽₂ P => B ⟨x, hx⟩ y₁) hzero
    have hy₂x : ω y₂ x = 0 := by rw [LinearMap.mem_ker.mp y₂.property, LinearMap.zero_apply]
    have hxy₂ : ω x y₂ = 0 := (hω.eq_iff).mpr hy₂x
    rw [← hy', map_add, hxy₁, hxy₂, add_zero, LinearMap.zero_apply]
  have hbot : P = ⊥ := le_bot_iff.mp ((le_inf le_rfl hpker).trans (disjoint_iff.mp hP.disjoint).le)
  rw [hbot, finrank_bot] at hdim
  omega

/-- A nonzero upper character and a rank-two lower alternating form can be
normalized while a mixed pairing is diagonalized on their kernels. -/
theorem exists_noncentralElementaryFour_bases
    (a : V →ₗ[𝔽₂] 𝔽₂) (ha : a ≠ 0) (ω : BilinForm 𝔽₂ W) (hω : ω.IsAlt)
    (hωrank : finrank 𝔽₂ ω.range = 2)
    (t : ω.ker →ₗ[𝔽₂] a.ker →ₗ[𝔽₂] 𝔽₂) {d k : ℕ}
    (hd : finrank 𝔽₂ V = 1 + d) (hk : finrank 𝔽₂ W = 2 + k) :
    ∃ r ≤ d, r ≤ k ∧ r = finrank 𝔽₂ t.flip.range ∧
      ∃ (bV : Basis (Fin (1 + d)) 𝔽₂ V) (bW : Basis (Fin (2 + k)) 𝔽₂ W)
        (bH : Basis (Fin d) 𝔽₂ a.ker) (bS : Basis (Fin k) 𝔽₂ ω.ker),
        (∀ i, a (bV i) = if i.val = 0 then 1 else 0) ∧
        (∀ i j, ω (bW i) (bW j) = binaryAlternatingEntry 1 i.val j.val) ∧
        (∀ i, bV (i.natAdd 1) = (bH i : V)) ∧
        (∀ j, bW (j.natAdd 2) = (bS j : W)) ∧
        ∀ i j, t (bS j) (bH i) = if i.val = j.val ∧ i.val < r then 1 else 0 := by
  classical
  have hA := finrank_binary_functional_range a ha
  have hH : finrank 𝔽₂ a.ker = d := by
    have h := a.finrank_range_add_finrank_ker
    omega
  have hS : finrank 𝔽₂ ω.ker = k := by
    have h := ω.finrank_range_add_finrank_ker
    omega
  obtain ⟨r, hrd, hrk, hr, bH, eS, hdiag⟩ :=
    exists_diagonalCommutatorPairing_bases t.flip hH hS
  let bS := Basis.ofEquivFun eS
  obtain ⟨A, hAc⟩ := a.ker.exists_isCompl
  obtain ⟨P, hPc⟩ := ω.ker.exists_isCompl
  have hAdim := (finrank_compl_ker a hAc.symm).trans hA
  let bA := finBasisOfFinrankEq 𝔽₂ A hAdim
  obtain ⟨bP, hbP⟩ := exists_rankTwo_complement_basis ω hω hωrank hPc.symm
  let bV := splitBasis hAc.symm bA bH
  let bW := splitBasis hPc.symm bP bS
  have hbV (i : Fin d) : bV (i.natAdd 1) = (bH i : V) := splitBasis_natAdd hAc.symm _ _ i
  have hbWL (i : Fin 2) : bW (i.castAdd k) = (bP i : W) := splitBasis_castAdd hPc.symm _ _ i
  have hbWR (i : Fin k) : bW (i.natAdd 2) = (bS i : W) := splitBasis_natAdd hPc.symm _ _ i
  refine ⟨r, hrd, hrk, hr, bV, bW, bH, bS, ?_, ?_, hbV, hbWR, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [show bV (j.castAdd d) = (bA j : V) from splitBasis_castAdd hAc.symm _ _ j]
      have hj : j.val = 0 := by
        have hjlt := j.isLt
        omega
      have hnot : a (bA j : V) ≠ 0 := by
        intro hz
        have hmem : (bA j : V) ∈ a.ker := LinearMap.mem_ker.mpr hz
        have hzero := Submodule.disjoint_def.mp hAc.symm.disjoint _ (bA j).property hmem
        exact bA.ne_zero j (Subtype.ext hzero)
      simpa [hj] using ((show ∀ z : 𝔽₂, z = 0 ∨ z = 1 by decide) _).resolve_left hnot
    · rw [hbV, LinearMap.mem_ker.mp (bH j).property]
      simp
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [hbWL, hbWL]
      exact hbP i j
    · rw [hbWL, hbWR]
      have hz : ω (bS j) (bP i) = 0 := by
        rw [LinearMap.mem_ker.mp (bS j).property, LinearMap.zero_apply]
      rw [(hω.eq_iff).mpr hz]
      unfold binaryAlternatingEntry
      have hi := i.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd]
      symm
      apply ite_eq_right
      omega
    · rw [hbWR, hbWL, LinearMap.mem_ker.mp (bS i).property, LinearMap.zero_apply]
      unfold binaryAlternatingEntry
      simp only [Fin.val_natAdd, Fin.val_castAdd]
      symm
      apply ite_eq_right
      omega
    · rw [hbWR, hbWR, LinearMap.mem_ker.mp (bS i).property, LinearMap.zero_apply]
      unfold binaryAlternatingEntry
      simp only [Fin.val_natAdd]
      symm
      apply ite_eq_right
      omega
  · intro i j
    rw [← LinearMap.flip_apply, hdiag, diagonalCommutatorPairing]
    have hbj : eS (bS j) = Pi.single j 1 := by
      rw [show bS j = eS.symm (Pi.single j 1) from congrFun (Basis.coe_ofEquivFun eS) j]
      exact eS.apply_symm_apply _
    by_cases hi : i.val < r
    · rw [dite_eq_left hi, hbj, LinearMap.proj_apply, Pi.single_apply]
      simp only [hi, and_true]
      simp only [Fin.ext_iff]
    · simp [hi]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_noncentralElementaryFour_bases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_noncentralElementaryFour_bases
