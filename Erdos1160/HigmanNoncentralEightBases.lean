module

public import Erdos1160.BinaryAlternatingBasis
public import Erdos1160.HigmanJacobiDiagonal

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Module
open LinearMap (BilinForm)

local notation "𝔽₂" => ZMod 2

private theorem exists_splitBasis {X : Type*} [AddCommGroup X] [Module 𝔽₂ X]
    {P Q : Submodule 𝔽₂ X} (h : IsCompl P Q) {m n : ℕ}
    (bP : Basis (Fin m) 𝔽₂ P) (bQ : Basis (Fin n) 𝔽₂ Q) :
    ∃ b : Basis (Fin (m + n)) 𝔽₂ X,
      (∀ i, b (i.castAdd n) = (bP i : X)) ∧ (∀ j, b (j.natAdd m) = (bQ j : X)) := by
  let b := ((bP.prod bQ).map (P.prodEquivOfIsCompl Q h)).reindex finSumFinEquiv
  refine ⟨b, fun i => ?_, fun j => ?_⟩ <;> simp [b, Basis.reindex_apply]

private theorem bijective_comp_subtype_of_surjective {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module 𝔽₂ X] [Module 𝔽₂ Y] (a : X →ₗ[𝔽₂] Y) (ha : Function.Surjective a)
    {A : Submodule 𝔽₂ X} (hA : IsCompl A a.ker) : Function.Bijective (a.comp A.subtype) := by
  constructor
  · intro x y hxy
    exact Subtype.ext ((LinearMap.disjoint_ker_iff_injOn (f := a)).mp hA.disjoint
      x.property y.property hxy)
  · intro y
    obtain ⟨x, rfl⟩ := ha y
    obtain ⟨⟨u, v⟩, huv⟩ := (A.prodEquivOfIsCompl a.ker hA).surjective x
    refine ⟨u, ?_⟩
    change a (u : X) = a x
    rw [← huv, Submodule.coe_prodEquivOfIsCompl', map_add, LinearMap.mem_ker.mp v.property, add_zero]

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module 𝔽₂ V] [Module 𝔽₂ W]
  [FiniteDimensional 𝔽₂ V] [FiniteDimensional 𝔽₂ W]

private theorem exists_alternating_complement_basis (ω : BilinForm 𝔽₂ W) (hω : ω.IsAlt)
    {r : ℕ} (hrank : finrank 𝔽₂ ω.range = r) {P : Submodule 𝔽₂ W} (hP : IsCompl P ω.ker) :
    ∃ p, 2 * p = r ∧ ∃ b : Basis (Fin r) 𝔽₂ P,
      ∀ i j, ω (b i) (b j) = binaryAlternatingEntry p i.val j.val := by
  have hdim : finrank 𝔽₂ P = r := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hP
    have hr := ω.finrank_range_add_finrank_ker
    omega
  have hPalt : (ω.restrict P).IsAlt := fun x => hω.self_eq_zero x
  have hker : (ω.restrict P).ker = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply Subtype.ext
    apply Submodule.disjoint_def.mp hP.disjoint _ x.property
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    obtain ⟨⟨y₁, y₂⟩, hy⟩ := (P.prodEquivOfIsCompl ω.ker hP).surjective y
    have hy' : (y₁ : W) + (y₂ : W) = y := hy
    have hxy₁ : ω (x : W) y₁ = 0 := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) y₁
    have hy₂x : ω y₂ x = 0 := by rw [LinearMap.mem_ker.mp y₂.property, LinearMap.zero_apply]
    have hxy₂ : ω x y₂ = 0 := (hω.eq_iff).mpr hy₂x
    rw [← hy', map_add, hxy₁, hxy₂, add_zero, LinearMap.zero_apply]
  obtain ⟨p, hp, b, hb⟩ := exists_binaryAlternatingBasis r hdim (ω.restrict P) hPalt
  have heq : 2 * p = r := by
    by_contra hne
    let i : Fin r := ⟨2 * p, by omega⟩
    have hmem : b i ∈ (ω.restrict P).ker := by
      apply LinearMap.mem_ker.mpr
      apply b.ext
      intro j
      change (ω.restrict P) (b i) (b j) = 0
      rw [hb]
      unfold binaryAlternatingEntry
      apply ite_eq_right
      dsimp only [i]
      omega
    exact b.ne_zero i (by simpa only [hker, Submodule.mem_bot] using hmem)
  exact ⟨p, heq, b, hb⟩

/-- The first two upper basis vectors realize the action coordinates. The
lower nondegenerate part has a symplectic basis, and the mixed pairing on the
two kernels is diagonal in their remaining bases. -/
theorem exists_noncentralEight_bases
    (a : V →ₗ[𝔽₂] (Fin 2 → 𝔽₂)) (ha : Function.Surjective a)
    (ω : BilinForm 𝔽₂ W) (hω : ω.IsAlt) {d r k : ℕ} (hωrank : finrank 𝔽₂ ω.range = r)
    (t : ω.ker →ₗ[𝔽₂] a.ker →ₗ[𝔽₂] 𝔽₂)
    (hd : finrank 𝔽₂ V = 2 + d) (hk : finrank 𝔽₂ W = r + k) :
    ∃ s ≤ d, s ≤ k ∧ s = finrank 𝔽₂ t.flip.range ∧ ∃ p, 2 * p = r ∧
      ∃ (bV : Basis (Fin (2 + d)) 𝔽₂ V) (bW : Basis (Fin (r + k)) 𝔽₂ W)
        (bH : Basis (Fin d) 𝔽₂ a.ker) (bS : Basis (Fin k) 𝔽₂ ω.ker),
        (∀ i : Fin 2, a (bV (i.castAdd d)) = Pi.single i 1) ∧
        (∀ i : Fin d, a (bV (i.natAdd 2)) = 0) ∧
        (∀ i j, ω (bW i) (bW j) = binaryAlternatingEntry p i.val j.val) ∧
        (∀ i, bV (i.natAdd 2) = (bH i : V)) ∧
        (∀ j, bW (j.natAdd r) = (bS j : W)) ∧
        ∀ i j, t (bS j) (bH i) = if i.val = j.val ∧ i.val < s then 1 else 0 := by
  classical
  have hA : finrank 𝔽₂ a.range = 2 := by
    rw [LinearMap.range_eq_top.mpr ha, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hH : finrank 𝔽₂ a.ker = d := by
    have h := a.finrank_range_add_finrank_ker
    omega
  have hS : finrank 𝔽₂ ω.ker = k := by
    have h := ω.finrank_range_add_finrank_ker
    omega
  obtain ⟨s, hsd, hsk, hs, bH, eS, hdiag⟩ :=
    exists_diagonalCommutatorPairing_bases t.flip hH hS
  let bS := Basis.ofEquivFun eS
  obtain ⟨A, hAc⟩ := a.ker.exists_isCompl
  obtain ⟨P, hPc⟩ := ω.ker.exists_isCompl
  let eA := LinearEquiv.ofBijective (a.comp A.subtype) (bijective_comp_subtype_of_surjective a ha hAc.symm)
  let bA := (Pi.basisFun 𝔽₂ (Fin 2)).map eA.symm
  obtain ⟨p, hp, bP, hbP⟩ := exists_alternating_complement_basis ω hω hωrank hPc.symm
  obtain ⟨bV, hbVL, hbVR⟩ := exists_splitBasis hAc.symm bA bH
  obtain ⟨bW, hbWL, hbWR⟩ := exists_splitBasis hPc.symm bP bS
  refine ⟨s, hsd, hsk, hs, p, hp, bV, bW, bH, bS, ?_, ?_, ?_, hbVR, hbWR, ?_⟩
  · intro i
    rw [hbVL]
    change eA (bA i) = _
    rw [show bA i = eA.symm (Pi.basisFun 𝔽₂ (Fin 2) i) from Basis.map_apply _ _ _,
      eA.apply_symm_apply, Pi.basisFun_apply]
  · intro i
    rw [hbVR]
    exact LinearMap.mem_ker.mp (bH i).property
  · have hzero (i j : ℕ) (h : r ≤ i ∨ r ≤ j) : binaryAlternatingEntry p i j = 0 := by
      unfold binaryAlternatingEntry
      apply ite_eq_right
      omega
    intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [hbWL, hbWL]
      exact hbP i j
    · rw [hbWL, hbWR, Fin.val_castAdd, Fin.val_natAdd, hzero _ _ (Or.inr (Nat.le_add_right _ _))]
      have hz : ω (bS j) (bP i) = 0 := by
        rw [LinearMap.mem_ker.mp (bS j).property, LinearMap.zero_apply]
      exact (hω.eq_iff).mpr hz
    · rw [hbWR, hbWL, Fin.val_natAdd, Fin.val_castAdd, hzero _ _ (Or.inl (Nat.le_add_right _ _)),
        LinearMap.mem_ker.mp (bS i).property, LinearMap.zero_apply]
    · rw [hbWR, hbWR, Fin.val_natAdd, Fin.val_natAdd, hzero _ _ (Or.inl (Nat.le_add_right _ _)),
        LinearMap.mem_ker.mp (bS i).property, LinearMap.zero_apply]
  · intro i j
    rw [← LinearMap.flip_apply, hdiag, diagonalCommutatorPairing]
    have hbj : eS (bS j) = Pi.single j 1 := by
      rw [show bS j = eS.symm (Pi.single j 1) from congrFun (Basis.coe_ofEquivFun eS) j]
      exact eS.apply_symm_apply _
    by_cases hi : i.val < s
    · rw [dite_eq_left hi, hbj, LinearMap.proj_apply, Pi.single_apply]
      simp only [hi, and_true, Fin.ext_iff]
    · simp [hi]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_noncentralEight_bases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_noncentralEight_bases
