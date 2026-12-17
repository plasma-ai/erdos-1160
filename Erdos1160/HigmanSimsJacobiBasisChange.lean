module

public import Erdos1160.HigmanJacobiDiagonal

import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.Hom

/-!
# Changing bases in the scalar leading Jacobi equation
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2

variable {V W : Type*} [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup W] [Module 𝔽₂ W]
variable {d k q : ℕ}

/-- The coefficients of an input wedge in the ordered pair basis. -/
noncomputable def simsJacobiPairCoordinates (bV : Module.Basis (Fin d) 𝔽₂ V) (x y : V) :
    Idx d → 𝔽₂ :=
  fun p => bV.coord p.val.1 x * bV.coord p.val.2 y - bV.coord p.val.2 x * bV.coord p.val.1 y

@[simp]
theorem simsJacobiPairCoordinates_diag (bV : Module.Basis (Fin d) 𝔽₂ V) (x y : V) (i : Fin d) :
    simsJacobiPairCoordinates bV x y ⟨(i, i), le_rfl⟩ = 0 := sub_self _

/-- The table of an alternating pairing in the chosen source and target coordinates. -/
noncomputable def simsJacobiTable (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    (bV : Module.Basis (Fin d) 𝔽₂ V) (eW : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂)) :
    Idx d → Fin k → 𝔽₂ :=
  fun p => eW (β (bV p.val.1) (bV p.val.2))

private theorem alternating_eq_sum_pairs (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    (halt : LinearMap.IsAlt β) (bV : Module.Basis (Fin d) 𝔽₂ V) (x y : V) :
    β x y = ∑ p : Idx d, simsJacobiPairCoordinates bV x y p • β (bV p.val.1) (bV p.val.2) := by
  classical
  let wedge (p : Idx d) : LinearMap.BilinForm 𝔽₂ V :=
    LinearMap.BilinForm.linMulLin (bV.coord p.val.1) (bV.coord p.val.2) -
      LinearMap.BilinForm.linMulLin (bV.coord p.val.2) (bV.coord p.val.1)
  let A : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W := ∑ p : Idx d,
    (wedge p).compr₂ ((LinearMap.id : 𝔽₂ →ₗ[𝔽₂] 𝔽₂).smulRight (β (bV p.val.1) (bV p.val.2)))
  have hA (u v : V) :
      A u v = ∑ p : Idx d, simsJacobiPairCoordinates bV u v p • β (bV p.val.1) (bV p.val.2) := by
    simp only [A, LinearMap.sum_apply, LinearMap.compr₂_apply, LinearMap.smulRight_apply,
      LinearMap.id_apply, wedge, LinearMap.sub_apply, LinearMap.BilinForm.linMulLin_apply,
      simsJacobiPairCoordinates]
  have hAalt : LinearMap.IsAlt A := by
    intro u
    rw [hA]
    simp [simsJacobiPairCoordinates, mul_comm]
  have hc (i j : Fin d) : bV.coord i (bV j) = if i = j then 1 else 0 := by
    simp [Module.Basis.coord_apply, Finsupp.single_apply, eq_comm]
  have hoff (i j l m : Fin d) (h : ¬ (i = j ∧ l = m)) :
      bV.coord i (bV j) * bV.coord l (bV m) = 0 := by
    by_cases hij : i = j
    · have hlm : l ≠ m := fun he => h ⟨hij, he⟩
      simp [hc, hij, hlm]
    · simp [hc, hij]
  have hstrict (i j : Fin d) (hij : i < j) : β (bV i) (bV j) = A (bV i) (bV j) := by
    rw [hA, Finset.sum_eq_single (⟨(i, j), hij.le⟩ : Idx d)]
    · simp [simsJacobiPairCoordinates, hc, hij.ne, hij.ne.symm]
    · rintro ⟨⟨u, v⟩, huv⟩ _ hn
      have hf : ¬ (u = i ∧ v = j) := by
        rintro ⟨rfl, rfl⟩
        exact hn rfl
      have hr : ¬ (v = i ∧ u = j) := by
        rintro ⟨rfl, rfl⟩
        exact (not_le_of_gt hij) huv
      change (bV.coord u (bV i) * bV.coord v (bV j) -
        bV.coord v (bV i) * bV.coord u (bV j)) • β (bV u) (bV v) = 0
      rw [hoff _ _ _ _ hf, hoff _ _ _ _ hr, sub_self, zero_smul]
    · simp
  have he : β = A := by
    apply LinearMap.ext_basis bV bV
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hstrict i j hij
    · exact (halt (bV i)).trans (hAalt (bV i)).symm
    · rw [← halt.neg (bV j) (bV i), ← hAalt.neg (bV j) (bV i), hstrict j i hji]
  exact (congrArg (fun M : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W => M x y) he).trans (hA x y)

/-- In the new table, an old pair evaluation is the linear combination
with the coefficients of the old input wedge. -/
theorem simsJacobiTable_evaluation (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (halt : LinearMap.IsAlt β)
    (bV : Module.Basis (Fin d) 𝔽₂ V) (eW : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂)) (x y : V) :
    (∑ p, simsJacobiPairCoordinates bV x y p • simsJacobiTable β bV eW p) = eW (β x y) := by
  rw [alternating_eq_sum_pairs β halt bV x y, map_sum]
  simp only [simsJacobiTable, map_smul]

/-- The table in a fixed pair of bases determines the alternating pairing. -/
theorem simsJacobiTable_injOn (bV : Module.Basis (Fin d) 𝔽₂ V)
    (eW : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂)) :
    Set.InjOn (fun β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W => simsJacobiTable β bV eW) {β | LinearMap.IsAlt β} := by
  intro β hβ γ hγ he
  change simsJacobiTable β bV eW = simsJacobiTable γ bV eW at he
  ext x y
  apply eW.injective
  rw [← simsJacobiTable_evaluation β hβ bV eW x y, ← simsJacobiTable_evaluation γ hγ bV eW x y, he]

/-- If the pivot values are independent, their evaluation coefficients are
independent, even when those pivots are no longer basis pairs. -/
theorem simsJacobiPairCoordinates_independent (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (halt : LinearMap.IsAlt β)
    (bV : Module.Basis (Fin d) 𝔽₂ V) (eW : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂))
    (x y : Fin q → V) (hp : LinearIndependent 𝔽₂ (fun i => β (x i) (y i))) :
    LinearIndependent 𝔽₂ (fun i => simsJacobiPairCoordinates bV (x i) (y i)) := by
  let F := Fintype.linearCombination 𝔽₂ (simsJacobiTable β bV eW)
  apply LinearIndependent.of_comp F
  have h := hp.map' eW.toLinearMap (LinearMap.ker_eq_bot.mpr eW.injective)
  have he : (fun i => F (simsJacobiPairCoordinates bV (x i) (y i))) =
      fun i => eW (β (x i) (y i)) := by
    funext i
    change Fintype.linearCombination 𝔽₂ (simsJacobiTable β bV eW)
      (simsJacobiPairCoordinates bV (x i) (y i)) = _
    rw [Fintype.linearCombination_apply, simsJacobiTable_evaluation β halt]
  change LinearIndependent 𝔽₂ (fun i => F (simsJacobiPairCoordinates bV (x i) (y i)))
  rwa [he]

/-- The scalar Jacobi equation becomes the kernel condition for the diagonal
coefficient map when the scalar pairing is diagonal in the chosen bases. -/
theorem simsJacobiTable_mem_ker (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W) (halt : LinearMap.IsAlt β)
    (Θ : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂) {a : ℕ} (ha : a ≤ k)
    (bV : Module.Basis (Fin d) 𝔽₂ V) (eW : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂))
    (hnorm : ∀ i w, Θ (bV i) w = diagonalCommutatorPairing ha i (eW w))
    (hJ : ∀ x y z, Θ x (β y z) + Θ y (β z x) + Θ z (β x y) = 0) :
    simsJacobiTable β bV eW ∈ (jacobiCoefficientMap (diagonalCommutatorPairing ha)).ker := by
  apply LinearMap.mem_ker.mpr
  funext p
  rcases p with ⟨⟨i, j, l⟩, hij, hjl⟩
  change diagonalCommutatorPairing ha i (eW (β (bV j) (bV l))) +
    diagonalCommutatorPairing ha j (eW (β (bV i) (bV l))) +
    diagonalCommutatorPairing ha l (eW (β (bV i) (bV j))) = 0
  rw [← hnorm, ← hnorm, ← hnorm]
  have hflip := congrArg (Θ (bV j)) (halt.neg (bV i) (bV l))
  rw [map_neg, ZMod.neg_eq_self_mod_two] at hflip
  rw [hflip]
  exact hJ _ _ _

/-- Choose the normalized bases from the scalar pairing alone. Each
alternating pairing with the Jacobi identity and the prescribed pivots
then yields a zero-diagonal table in the diagonal affine fibre. -/
theorem exists_simsJacobiBasisChange [FiniteDimensional 𝔽₂ V] [FiniteDimensional 𝔽₂ W]
    (Θ : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂) (hd : Module.finrank 𝔽₂ V = d) (hk : Module.finrank 𝔽₂ W = k)
    (x y : Fin q → V) (z : Fin q → W) (hz : LinearIndependent 𝔽₂ z) :
    ∃ a ≤ d, ∃ ha : a ≤ k, a = Module.finrank 𝔽₂ Θ.range ∧
      ∃ (bV : Module.Basis (Fin d) 𝔽₂ V) (eW : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂)),
        ∀ (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W), LinearMap.IsAlt β →
          (∀ x y z, Θ x (β y z) + Θ y (β z x) + Θ z (β x y) = 0) →
          (∀ i, β (x i) (y i) = z i) →
          let T := simsJacobiTable β bV eW
          let p (i : Fin q) := simsJacobiPairCoordinates bV (x i) (y i)
          (∀ i, T ⟨(i, i), le_rfl⟩ = 0) ∧
          T ∈ (jacobiCoefficientMap (diagonalCommutatorPairing ha)).ker ∧
          LinearIndependent 𝔽₂ p ∧
          ∀ i, (∑ j, p i j • T j) = eW (z i) := by
  obtain ⟨a, had, ha, hrank, bV, eW, hnorm⟩ := exists_diagonalCommutatorPairing_bases Θ hd hk
  refine ⟨a, had, ha, hrank, bV, eW, fun β halt hJ hp => ?_⟩
  have hvalues : LinearIndependent 𝔽₂ (fun i => β (x i) (y i)) := by
    rw [funext hp]
    exact hz
  refine ⟨fun i => ?_, simsJacobiTable_mem_ker β halt Θ ha bV eW hnorm hJ,
    simsJacobiPairCoordinates_independent β halt bV eW x y hvalues, fun i => ?_⟩
  · change eW (β (bV i) (bV i)) = 0
    rw [halt (bV i), map_zero]
  · exact (simsJacobiTable_evaluation β halt bV eW (x i) (y i)).trans (congrArg eW (hp i))

end Erdos1160.Higman
