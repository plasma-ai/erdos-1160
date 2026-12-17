module

public import Erdos1160.BinarySurjectionCoordinates
import Erdos1160.HigmanBinaryRankOnePencil
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

private theorem exists_fin_three_permutation (i j : Fin 3) (hne : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have h₀ : τ 0 = i := Equiv.swap_apply_left _ _
  have h₁ : τ 1 ≠ i := by
    rw [← h₀]
    exact fun h => (by decide : (1 : Fin 3) ≠ 0) (τ.injective h)
  let σ := τ.trans (Equiv.swap (τ 1) j)
  refine ⟨σ, ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (τ 1) j (τ 0) = i
  rw [h₀, Equiv.swap_apply_of_ne_of_ne h₁.symm hne]

/-- Two independent lower functionals can be put in the first coordinates
while confining the binary action to the first three basis vectors. -/
theorem exists_binary_two_functional_coordinates_with_support {W : Type*}
    [AddCommGroup W] [Module 𝔽₂ W] [FiniteDimensional 𝔽₂ W] {k : ℕ}
    (hk : Module.finrank 𝔽₂ W = k) (B : W →ₗ[𝔽₂] (Fin 3 → 𝔽₂))
    (b₀ b₁ : W →ₗ[𝔽₂] 𝔽₂) (hb₀ : b₀ ≠ 0) (hb₁ : b₁ ≠ 0) (hneq : b₀ ≠ b₁)
    (hproj : (∃ i j : Fin 3, b₀ = (LinearMap.proj i).comp B ∧
      b₁ = (LinearMap.proj j).comp B) ∨ ∃ z, ∀ x, B x = b₀ x • z) :
    ∃ (hk₂ : 2 ≤ k) (w : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂)),
      (∀ x, b₀ x = w x (Fin.castLE hk₂ 0)) ∧
      (∀ x, b₁ x = w x (Fin.castLE hk₂ 1)) ∧
      ∀ j : Fin k, 3 ≤ j.val → B (w.symm (Pi.single j 1)) = 0 := by
  let P : W →ₗ[𝔽₂] (Fin 2 → 𝔽₂) := LinearMap.pi (fun s => if s = 0 then b₀ else b₁)
  have hP₀ (x : W) : P x 0 = b₀ x := rfl
  have hP₁ (x : W) : P x 1 = b₁ x := rfl
  have hP : Function.Surjective P := by
    intro f
    obtain ⟨x, hx₀, hx₁⟩ := exists_binary_evaluation_one_zero b₀ b₁ hb₀ hneq
    obtain ⟨y, hy₁, hy₀⟩ := exists_binary_evaluation_one_zero b₁ b₀ hb₁ hneq.symm
    refine ⟨f 0 • x + f 1 • y, ?_⟩
    funext i
    fin_cases i
    · change P (f 0 • x + f 1 • y) 0 = f 0
      rw [hP₀]
      simp [hx₀, hy₀]
    · change P (f 0 • x + f 1 • y) 1 = f 1
      rw [hP₁]
      simp [hx₁, hy₁]
  have finish (hker : P.ker ≤ B.ker) :
      ∃ (hk₂ : 2 ≤ k) (w : W ≃ₗ[𝔽₂] (Fin k → 𝔽₂)),
        (∀ x, b₀ x = w x (Fin.castLE hk₂ 0)) ∧
        (∀ x, b₁ x = w x (Fin.castLE hk₂ 1)) ∧
        ∀ j : Fin k, 3 ≤ j.val → B (w.symm (Pi.single j 1)) = 0 := by
    obtain ⟨hk₂, w, hw⟩ := exists_binary_coordinate_equiv_of_surjective hk P hP
    refine ⟨hk₂, w, fun x => (hP₀ x).symm.trans (hw x 0),
      fun x => (hP₁ x).symm.trans (hw x 1), ?_⟩
    intro j hj
    apply LinearMap.mem_ker.mp
    apply hker
    apply LinearMap.mem_ker.mpr
    funext s
    have hne : Fin.castLE hk₂ s ≠ j := by
      intro h
      have hs := s.isLt
      have heq : s.val = j.val := congrArg Fin.val h
      omega
    rw [hw, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hne]
    rfl
  rcases hproj with ⟨i, j, h₀, h₁⟩ | ⟨z, hz⟩
  · by_cases hr : 3 ≤ Module.finrank 𝔽₂ B.range
    · have hB : Function.Surjective B := by
        apply LinearMap.range_eq_top.mp
        apply Submodule.eq_of_le_of_finrank_le le_top
        simpa only [finrank_top, Module.finrank_fin_fun] using hr
      have hij : i ≠ j := by
        intro hij
        subst j
        exact hneq (h₀.trans h₁.symm)
      obtain ⟨σ, hσ₀, hσ₁⟩ := exists_fin_three_permutation i j hij
      let Q : W →ₗ[𝔽₂] (Fin 3 → 𝔽₂) :=
        LinearMap.pi (fun s => (LinearMap.proj (σ s)).comp B)
      have hQeval (x : W) (s : Fin 3) : Q x s = B x (σ s) := rfl
      have hQ : Function.Surjective Q := by
        intro f
        obtain ⟨x, hx⟩ := hB (fun s => f (σ.symm s))
        refine ⟨x, ?_⟩
        funext s
        rw [hQeval, hx]
        change f (σ.symm (σ s)) = f s
        rw [Equiv.symm_apply_apply]
      obtain ⟨hk₃, w, hw⟩ := exists_binary_coordinate_equiv_of_surjective hk Q hQ
      let hk₂ : 2 ≤ k := (by decide : 2 ≤ 3).trans hk₃
      have hc₀ : Fin.castLE hk₃ (0 : Fin 3) = Fin.castLE hk₂ (0 : Fin 2) := Fin.ext rfl
      have hc₁ : Fin.castLE hk₃ (1 : Fin 3) = Fin.castLE hk₂ (1 : Fin 2) := Fin.ext rfl
      refine ⟨hk₂, w, ?_, ?_, ?_⟩
      · intro x
        rw [h₀, ← hc₀, ← hw, hQeval, hσ₀]
        rfl
      · intro x
        rw [h₁, ← hc₁, ← hw, hQeval, hσ₁]
        rfl
      · intro j' hj'
        funext t
        let s := σ.symm t
        have hne : Fin.castLE hk₃ s ≠ j' := by
          intro h
          have hs := s.isLt
          have heq : s.val = j'.val := congrArg Fin.val h
          omega
        have h := hw (w.symm (Pi.single j' 1)) s
        rw [hQeval, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne hne] at h
        simpa [s] using h
    · have hker : B.ker ≤ P.ker := by
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        funext s
        fin_cases s
        · change P x 0 = 0
          rw [hP₀, h₀]
          change B x i = 0
          rw [hx]
          rfl
        · change P x 1 = 0
          rw [hP₁, h₁]
          change B x j = 0
          rw [hx]
          rfl
      have hPdim : Module.finrank 𝔽₂ P.range = 2 := by
        rw [LinearMap.range_eq_top.mpr hP, finrank_top, Module.finrank_fin_fun]
      have hkerdim : Module.finrank 𝔽₂ P.ker ≤ Module.finrank 𝔽₂ B.ker := by
        have hPnull := P.finrank_range_add_finrank_ker
        have hBnull := B.finrank_range_add_finrank_ker
        omega
      exact finish (Submodule.eq_of_le_of_finrank_le hker hkerdim).ge
  · apply finish
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have h : b₀ x = 0 := by rw [← hP₀, hx]; rfl
    rw [hz, h, zero_smul]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_binary_two_functional_coordinates_with_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_binary_two_functional_coordinates_with_support
