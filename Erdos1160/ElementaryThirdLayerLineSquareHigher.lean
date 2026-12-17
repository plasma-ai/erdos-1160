module

public import Erdos1160.ElementaryThirdLayerPairingSquareCoverage
public import Erdos1160.ElementaryThirdLayerSquareRelations
import Erdos1160.HigmanRankOneActionSquareConstraint
import Erdos1160.SecondLayerSquareMap
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

local notation "𝔽₂" => ZMod 2

/-- For a nonzero rank-one action on a central elementary third layer, a
nonzero functional annihilating the action line gives a lower square
functional distinct from the lower action functional. -/
theorem elementaryThirdLayer_line_squareFunctional_of_annihilator {G B : Type*} [Group G]
    [AddCommGroup B] [Module 𝔽₂ B]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative B) (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] B)
      (a : V →ₗ[𝔽₂] 𝔽₂) (b : W →ₗ[𝔽₂] 𝔽₂) (z₀ : B) (ℓ : B →ₗ[𝔽₂] 𝔽₂),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (w y) (v x)))) : G) = ⁅(y : G), x⁆) →
      (∀ (u : W) (t : V), c u t = (a t * b u) • z₀) → a ≠ 0 → b ≠ 0 → z₀ ≠ 0 → ℓ ≠ 0 → ℓ z₀ = 0 →
      ∃ s : W →ₗ[𝔽₂] B,
        (∀ y : R, ((e.symm (Multiplicative.ofAdd (s (w y)))) : G) = (y : G) ^ 2) ∧
        let τ := ℓ.comp s
        τ ≠ 0 ∧ τ ≠ b ∧
          ∀ x y : G, τ (w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩) = 0 := by
  dsimp only
  intro e c a b z₀ ℓ hc hfac ha hb hz₀ hℓ hℓz
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let v (x : G) : V := Additive.ofMul (qV ⟨x, mem_top x⟩)
  let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  let P (x y : G) : W := w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩
  let Q (x : G) : W := w ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩
  obtain ⟨s, hs⟩ := exists_elementaryThirdLayer_square_map hcent e
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_eq_one 𝔽₂ hz₀
  let τ : W →ₗ[𝔽₂] 𝔽₂ := ℓ.comp s
  let σ : W →ₗ[𝔽₂] 𝔽₂ := μ.comp s
  have hℓc (u : W) (t : V) : ℓ (c u t) = 0 := by
    rw [hfac, map_smul, hℓz, smul_zero]
  have hμc (u : W) (t : V) : μ (c u t) = a t * b u := by
    rw [hfac, map_smul, hμ, smul_eq_mul, mul_one]
  have hτne : τ ≠ 0 := by
    intro hτ
    apply hℓ
    exact elementaryThirdLayer_functional_eq_zero_of_annihilate_pairing_square hcent e c s hc hs ℓ hℓc
      (fun u => DFunLike.congr_fun hτ u)
  obtain ⟨hsquare, hdiag⟩ := elementaryThirdLayer_pairing_square_relations e c s hc hs
  have hτcomm (x y : G) : τ (P x y) = 0 := by
    have h := congrArg (fun u : B => ℓ u) (hsquare x y)
    change ℓ (c (Q x) (v y)) = ℓ (c (P x y) (v x) + s (P x y)) at h
    rw [map_add, hℓc, hℓc, zero_add] at h
    exact h.symm
  obtain ⟨q, β, hq, hβ, _, hquad, hspan⟩ := exists_secondLayer_square_polarization G
  have hv : Function.Surjective v := by
    intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) x.toMul
    refine ⟨y, ?_⟩
    change Additive.ofMul (qV y) = x
    rw [hy, ofMul_toMul]
  have hsym (x y : V) : β x y = β y x := by
    have h := (hquad x y).symm.trans ((congrArg q (add_comm x y)).trans (hquad y x))
    rw [add_comm (q y) (q x)] at h
    exact add_left_cancel h
  have hspan' : Submodule.span 𝔽₂ (Set.range q ∪ Set.range (fun p : V × V => β p.1 p.2)) = ⊤ :=
    top_unique (by rw [← hspan]; exact Submodule.span_mono Set.subset_union_left)
  have hτne_b : τ ≠ b := by
    apply Higman.rankOneAction_squareFunctional_ne a b τ σ ha hb q β hsym hspan'
    · intro x y
      obtain ⟨u, rfl⟩ := hv x
      obtain ⟨t, rfl⟩ := hv y
      rw [hβ]
      exact hτcomm u t
    · intro x
      obtain ⟨u, rfl⟩ := hv x
      have h := congrArg (fun z : B => μ z) (hdiag u)
      change μ (c (Q u) (v u)) = μ 0 at h
      rw [hq]
      simpa only [hμc, map_zero] using h
    · intro x y
      obtain ⟨u, rfl⟩ := hv x
      obtain ⟨t, rfl⟩ := hv y
      have h := congrArg (fun z : B => μ z) (hsquare u t)
      change μ (c (Q u) (v t)) = μ (c (P u t) (v u) + s (P u t)) at h
      rw [map_add, hμc, hμc] at h
      rw [hq, hβ]
      exact h
  exact ⟨s, hs, hτne, hτne_b, hτcomm⟩

/-- A central elementary third layer with three binary coordinates and a
nonzero rank-one action has a square functional independent of the lower
function appearing in the action. It kills every projected ambient commutator. -/
theorem elementaryThirdLayer_line_squareFunctional_order_eight {G : Type*} [Group G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (Fin 3 → 𝔽₂)) (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] (Fin 3 → 𝔽₂))
      (a : V →ₗ[𝔽₂] 𝔽₂) (b : W →ₗ[𝔽₂] 𝔽₂) (z₀ : Fin 3 → 𝔽₂),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (w y) (v x)))) : G) = ⁅(y : G), x⁆) →
      (∀ (u : W) (t : V), c u t = (a t * b u) • z₀) → a ≠ 0 → b ≠ 0 → z₀ ≠ 0 →
      ∃ (ℓ : (Fin 3 → 𝔽₂) →ₗ[𝔽₂] 𝔽₂) (s : W →ₗ[𝔽₂] (Fin 3 → 𝔽₂)),
        ℓ ≠ 0 ∧ ℓ z₀ = 0 ∧
        (∀ y : R, ((e.symm (Multiplicative.ofAdd (s (w y)))) : G) = (y : G) ^ 2) ∧
        let τ := ℓ.comp s
        τ ≠ 0 ∧ τ ≠ b ∧
          ∀ x y : G, τ (w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩) = 0 := by
  dsimp only
  intro e c a b z₀ hc hfac ha hb hz₀
  let P : Submodule 𝔽₂ (Fin 3 → 𝔽₂) := Submodule.span 𝔽₂ {z₀}
  have hPtop : P < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro htop
    have h : Module.finrank 𝔽₂ P = 1 := finrank_span_singleton hz₀
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    exact (by decide : ¬ (3 : ℕ) = 1) h
  obtain ⟨ℓ, hℓ, hP⟩ := P.exists_le_ker_of_lt_top hPtop
  have hℓz : ℓ z₀ = 0 := LinearMap.mem_ker.mp (hP (Submodule.subset_span (Set.mem_singleton z₀)))
  obtain ⟨s, hs, hτ⟩ := elementaryThirdLayer_line_squareFunctional_of_annihilator hcent e c a b z₀ ℓ hc hfac
    ha hb hz₀ hℓ hℓz
  exact ⟨ℓ, s, hℓ, hℓz, hs, hτ⟩

end Erdos1160

/-- info: 'Erdos1160.elementaryThirdLayer_line_squareFunctional_of_annihilator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryThirdLayer_line_squareFunctional_of_annihilator

/-- info: 'Erdos1160.elementaryThirdLayer_line_squareFunctional_order_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryThirdLayer_line_squareFunctional_order_eight
