module

public import Erdos1160.ThirdLayerCommonOutput
import Erdos1160.HigmanBinaryRankOneFactor
import Erdos1160.HigmanBinaryRankOnePencil
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

private theorem surjective_of_spanning_pencil {V W X : Type*} [AddCommGroup X] [Module 𝔽₂ X]
    (c : V → W → (Fin 2 → 𝔽₂))
    (hspan : Submodule.span 𝔽₂ (Set.range (fun p : V × W => c p.1 p.2)) = ⊤)
    (f : X →ₗ[𝔽₂] (Fin 2 → 𝔽₂)) (hf : ∀ v w, c v w ∈ f.range) : Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨v, w⟩, rfl⟩
  exact hf v w

/-- If the values span the binary plane and every scalar projection has rank at most one,
the pencil factors through one scalar functional on one side and a surjection on the other. -/
theorem binary_spanning_rankOne_pencil_forms {V W : Type*}
    [AddCommGroup V] [Module 𝔽₂ V] [FiniteDimensional 𝔽₂ V]
    [AddCommGroup W] [Module 𝔽₂ W]
    (c : V →ₗ[𝔽₂] W →ₗ[𝔽₂] (Fin 2 → 𝔽₂))
    (hRank : ∀ ℓ : (Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂,
      Module.finrank 𝔽₂ (c.compr₂ ℓ).range ≤ 1)
    (hspan : Submodule.span 𝔽₂ (Set.range (fun p : V × W => c p.1 p.2)) = ⊤) :
    (∃ (a : V →ₗ[𝔽₂] 𝔽₂), a ≠ 0 ∧ ∃ b : W →ₗ[𝔽₂] (Fin 2 → 𝔽₂),
      Function.Surjective b ∧ ∀ v w, c v w = a v • b w) ∨
    (∃ (b : W →ₗ[𝔽₂] 𝔽₂), b ≠ 0 ∧ ∃ a : V →ₗ[𝔽₂] (Fin 2 → 𝔽₂),
      Function.Surjective a ∧ ∀ v w, c v w = b w • a v) := by
  have hproj (i : Fin 2) : (LinearMap.proj i : (Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) ≠ 0 := by
    intro h
    have he := congrArg (fun f : (Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ => f (Pi.single i 1)) h
    simp at he
  have hnonzero (ℓ : (Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) (hℓ : ℓ ≠ 0) : c.compr₂ ℓ ≠ 0 := by
    intro h
    apply hℓ
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨v, w⟩, rfl⟩
    exact LinearMap.mem_ker.mpr (congrArg (fun f : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂ => f v w) h)
  have hone (ℓ : (Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) (hℓ : ℓ ≠ 0) :
      Module.finrank 𝔽₂ (c.compr₂ ℓ).range = 1 := by
    have hle := hRank ℓ
    by_contra hn
    have he := Submodule.finrank_eq_zero.mp
      (show Module.finrank 𝔽₂ (c.compr₂ ℓ).range = 0 by omega)
    exact hnonzero ℓ hℓ (LinearMap.range_eq_bot.mp he)
  let ℓ₀ : (Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ := LinearMap.proj 0
  let ℓ₁ : (Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂ := LinearMap.proj 1
  obtain ⟨a₀, b₀, ha₀, hb₀, h₀⟩ := exists_binary_rankOne_factors (c.compr₂ ℓ₀) (hone ℓ₀ (hproj 0))
  obtain ⟨a₁, b₁, ha₁, hb₁, h₁⟩ := exists_binary_rankOne_factors (c.compr₂ ℓ₁) (hone ℓ₁ (hproj 1))
  have hsum : a₀.smulRight b₀ + a₁.smulRight b₁ = c.compr₂ (ℓ₀ + ℓ₁) := by
    rw [h₀, h₁]
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro w
    rfl
  have hcoord₀ (v : V) (w : W) : c v w 0 = a₀ v * b₀ w :=
    (congrArg (fun f : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂ => f v w) h₀).symm
  have hcoord₁ (v : V) (w : W) : c v w 1 = a₁ v * b₁ w :=
    (congrArg (fun f : V →ₗ[𝔽₂] W →ₗ[𝔽₂] 𝔽₂ => f v w) h₁).symm
  obtain ha | hb := binary_rankOne_pencil_eq_factors a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁
    (by rw [hsum]; exact hRank (ℓ₀ + ℓ₁))
  · let b := LinearMap.pi ![b₀, b₁]
    have hfac (v : V) (w : W) : c v w = a₀ v • b w := by
      ext i
      fin_cases i
      · exact hcoord₀ v w
      · change c v w 1 = a₀ v * b₁ w
        rw [hcoord₁, ha]
    refine Or.inl ⟨a₀, ha₀, b, surjective_of_spanning_pencil (fun v w => c v w) hspan b ?_, hfac⟩
    intro v w
    exact ⟨a₀ v • w, by rw [map_smul, ← hfac]⟩
  · let a := LinearMap.pi ![a₀, a₁]
    have hfac (v : V) (w : W) : c v w = b₀ w • a v := by
      ext i
      fin_cases i
      · change c v w 0 = b₀ w * a₀ v
        rw [hcoord₀, mul_comm]
      · change c v w 1 = b₀ w * a₁ v
        rw [hcoord₁, hb, mul_comm]
    refine Or.inr ⟨b₀, hb₀, a, surjective_of_spanning_pencil (fun v w => c v w) hspan a ?_, hfac⟩
    intro v w
    exact ⟨b₀ w • v, by rw [map_smul, ← hfac]⟩

/-- A spanning binary rank-one pencil coming from group commutators has a common
input functional and a surjective linear map on the second layer. -/
theorem thirdLayer_spanning_rankOne_pencil {G : Type*} [Group G] [Finite G]
    (φ : Multiplicative (Fin 2 → 𝔽₂) →* G) (hφ : Function.Injective φ) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] (Fin 2 → 𝔽₂)),
      (∀ (y : R) (x : G), φ (Multiplicative.ofAdd (c (w y) (v x))) = ⁅(y : G), x⁆) →
      (∀ ℓ : (Fin 2 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂, Module.finrank 𝔽₂ (c.flip.compr₂ ℓ).range ≤ 1) →
      Submodule.span 𝔽₂ (Set.range (fun p : W × V => c p.1 p.2)) = ⊤ →
      ∃ (a : V →ₗ[𝔽₂] 𝔽₂), a ≠ 0 ∧ ∃ b : W →ₗ[𝔽₂] (Fin 2 → 𝔽₂),
        Function.Surjective b ∧ ∀ w v, c w v = a v • b w := by
  dsimp only
  intro c hc hRank hspan
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : FiniteDimensional 𝔽₂ V := Module.Finite.of_finite
  have hspan' : Submodule.span 𝔽₂ (Set.range (fun p : V × W => c.flip p.1 p.2)) = ⊤ := by
    have he : Set.range (fun p : V × W => c.flip p.1 p.2) =
        Set.range (fun p : W × V => c p.1 p.2) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨x, y⟩, rfl⟩
        exact ⟨(y, x), rfl⟩
      · rintro _ ⟨⟨y, x⟩, rfl⟩
        exact ⟨(x, y), rfl⟩
    rw [he, hspan]
  obtain ⟨a, ha, b, hb, hfac⟩ | ⟨b, hb, a, ha, hfac⟩ :=
    binary_spanning_rankOne_pencil_forms c.flip hRank hspan'
  · exact ⟨a, ha, b, hb, fun w v => hfac v w⟩
  · exfalso
    obtain ⟨x, hx⟩ := ha (Pi.single 0 1)
    obtain ⟨y, hy⟩ := ha (Pi.single 1 1)
    apply hb
    apply thirdLayer_common_output_eq_zero φ hφ a b (fun r z => by rw [← hfac]; exact hc r z)
      (u := x) (t := y)
    · rw [hx]
      intro h
      have he := congrFun h 0
      simp at he
    · rw [hy]
      intro h
      have he := congrFun h 1
      simp at he
    · rw [map_add, hx, hy]
      intro h
      have he := congrFun h 0
      simp at he

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.binary_spanning_rankOne_pencil_forms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.binary_spanning_rankOne_pencil_forms

/-- info: 'Erdos1160.Higman.thirdLayer_spanning_rankOne_pencil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirdLayer_spanning_rankOne_pencil
