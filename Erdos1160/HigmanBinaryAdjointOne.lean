module

public import Erdos1160.HigmanBinaryRankOneFactor
public import Erdos1160.HigmanBinaryRankOnePencil
import all Erdos1160.HigmanSimsRankOneMixedSpace

/-!
# Binary mixed brackets with one-dimensional adjoint images
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

variable {V W Z : Type*} [AddCommGroup V] [Module 𝔽₂ V]
  [AddCommGroup W] [Module 𝔽₂ W] [AddCommGroup Z] [Module 𝔽₂ Z]

/-- A linear family of binary maps of rank at most one either has a common
input functional or has a single possible nonzero value. -/
theorem binary_low_adjoint_factor [FiniteDimensional 𝔽₂ Z] (M : V →ₗ[𝔽₂] W →ₗ[𝔽₂] Z)
    (hr : ∀ x, Module.finrank 𝔽₂ (M x).range ≤ 1) (hn : ∃ x, M x ≠ 0) :
    (∃ (b : W →ₗ[𝔽₂] 𝔽₂) (A : V →ₗ[𝔽₂] Z), b ≠ 0 ∧ ∀ x w, M x w = b w • A x) ∨
    ∃ z : Z, ∀ x w, M x w = 0 ∨ M x w = z := by
  classical
  let I := {x : V // M x ≠ 0}
  obtain ⟨x₀, hx₀⟩ := hn
  let i₀ : I := ⟨x₀, hx₀⟩
  have hone (x : I) : Module.finrank 𝔽₂ (M x.val).range = 1 := by
    have h := hr x.val
    by_contra! he
    exact x.property (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)))
  choose b z hb hz hf using fun x : I => exists_binary_rankOne_factors _ (hone x)
  have hp (x y : I) : b x = b y ∨ z x = z y := by
    apply binary_rankOne_pencil_eq_factors _ _ _ _ (hb _) (hb _) (hz _) (hz _)
    rw [hf, hf, ← map_add]
    exact hr _
  have hval (x : I) (w : W) : b x w • z x = M x.val w :=
    congrArg (fun f : W →ₗ[𝔽₂] Z => f w) (hf x)
  rcases common_factors i₀ b z hp with h | h
  · left
    obtain ⟨w₀, hw₀⟩ := exists_binary_evaluation_one (b i₀) (hb i₀)
    refine ⟨b i₀, M.flip w₀, hb i₀, fun x w => ?_⟩
    change M x w = b i₀ w • M x w₀
    by_cases he : M x = 0
    · simp [he]
    let i : I := ⟨x, he⟩
    have hv : z i = M x w₀ := by simpa only [h i, hw₀, one_smul] using hval i w₀
    simpa only [h i, hv] using (hval i w).symm
  · right
    refine ⟨z i₀, fun x w => ?_⟩
    by_cases he : M x = 0
    · exact Or.inl (by simp [he])
    let i : I := ⟨x, he⟩
    rcases (show ∀ a : 𝔽₂, a = 0 ∨ a = 1 by decide) (b i w) with hw | hw
    · exact Or.inl (by simpa only [hw, zero_smul] using (hval i w).symm)
    · exact Or.inr (by simpa only [hw, one_smul, h i] using (hval i w).symm)

/-- Under the binary square law, a common input functional annihilates all
first brackets if the other factor takes two distinct nonzero values. -/
theorem binary_pairing_zero_of_square_factor (D : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    (A : V →ₗ[𝔽₂] Z) (b : W →ₗ[𝔽₂] 𝔽₂) (S : V → W) (ρ : W → Z)
    (hsym : ∀ x y, D x y = D y x)
    (hdiag : ∀ x, b (S x) • A x = 0)
    (hsq : ∀ x y, ρ (D x y) = b (S x) • A y + b (D x y) • A x)
    {u v : V} (hu : A u ≠ 0) (hv : A v ≠ 0) (huv : A u ≠ A v) :
    ∀ x y, b (D x y) = 0 := by
  have hS (x : V) (hx : A x ≠ 0) : b (S x) = 0 := by
    apply ((show ∀ a : 𝔽₂, a = 0 ∨ a = 1 by decide) _).resolve_right
    intro h
    exact hx (by simpa only [h, one_smul] using hdiag x)
  have hdiff (x y : V) (hx : A x ≠ 0) (hy : A y ≠ 0) (hxy : A x ≠ A y) :
      b (D x y) = 0 := by
    apply ((show ∀ a : 𝔽₂, a = 0 ∨ a = 1 by decide) _).resolve_right
    intro h
    have he := (hsq x y).symm.trans ((congrArg ρ (hsym x y)).trans (hsq y x))
    exact hxy (by simpa only [← hsym x y, h, hS x hx, hS y hy, zero_smul, zero_add, one_smul] using he)
  have hrow (x y : V) (hx : A x ≠ 0) : b (D x y) = 0 := by
    obtain ⟨w, hw, hxw⟩ : ∃ w, A w ≠ 0 ∧ A x ≠ A w := by
      by_cases h : A x = A u
      · exact ⟨v, hv, by simpa only [h] using huv⟩
      · exact ⟨u, hu, h⟩
    have hd := hdiff x w hx hw hxw
    by_cases hy : A y = 0
    · have he : A (y + w) = A w := by simp [hy]
      have h := hdiff x (y+w) hx (by simpa only [he] using hw) (by simpa only [he] using hxw)
      simpa only [map_add, hd, add_zero] using h
    by_cases hxy : A x = A y
    · have he : A (y - w) = A x - A w := by simp [← hxy]
      have hn : A (y-w) ≠ 0 := by rw [he]; exact sub_ne_zero.mpr hxw
      have hdif : A x ≠ A (y-w) := by
        rw [he]
        intro e
        apply hw
        simpa only [sub_self, sub_sub_self] using (congrArg (fun z => A x - z) e).symm
      have h := hdiff x (y-w) hx hn hdif
      simpa only [map_sub, hd, sub_zero] using h
    exact hdiff x y hx hy hxy
  intro x y
  by_cases hx : A x = 0
  · have h := hrow (x+u) y (by simpa only [map_add, hx, zero_add] using hu)
    simpa only [map_add, LinearMap.add_apply, hrow u y hu, add_zero] using h
  exact hrow x y hx

end Erdos1160.Higman
