module

public import Erdos1160.ElementaryThirdLayerSquareRelations
import Erdos1160.HigmanRankOneActionSquareConstraint
import Erdos1160.SecondLayerSquareMap
import Mathlib.LinearAlgebra.Pi

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

local notation "𝔽₂" => ZMod 2

/-- When the rank-one action lies in the first coordinate of a central elementary
third layer, the other square coordinate is a nonzero functional distinct from
the action's lower functional. It kills the images of all ambient commutators. -/
theorem elementaryThirdLayer_line_squareFunctional {G : Type*} [Group G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (Fin 2 → 𝔽₂))
      (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] (Fin 2 → 𝔽₂)) (a : V →ₗ[𝔽₂] 𝔽₂) (b : W →ₗ[𝔽₂] 𝔽₂),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (w y) (v x)))) : G) = ⁅(y : G), x⁆) →
      (∀ (u : W) (t : V), c u t = a t • (Pi.single (0 : Fin 2) (b u) : Fin 2 → 𝔽₂)) → a ≠ 0 → b ≠ 0 →
      ∃ s : W →ₗ[𝔽₂] (Fin 2 → 𝔽₂),
        (∀ y : R, ((e.symm (Multiplicative.ofAdd (s (w y)))) : G) = (y : G) ^ 2) ∧
        let τ := (LinearMap.proj 1).comp s
        τ ≠ 0 ∧ τ ≠ b ∧
          ∀ x y : G, τ (w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩) = 0 := by
  dsimp only
  intro e c a b hc hfac ha hb
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let v (x : G) : V := Additive.ofMul (qV ⟨x, mem_top x⟩)
  let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  let B (x y : G) : W := w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩
  let Q (x : G) : W := w ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩
  obtain ⟨s, hs⟩ := exists_elementaryThirdLayer_square_map hcent e
  let τ : W →ₗ[𝔽₂] 𝔽₂ := (LinearMap.proj 1).comp s
  let σ : W →ₗ[𝔽₂] 𝔽₂ := (LinearMap.proj 0).comp s
  have hcoord₁ (u : W) (t : V) : c u t 1 = 0 := by
    rw [hfac]
    simp
  have hcoord₀ (u : W) (t : V) : c u t 0 = a t * b u := by
    rw [hfac]
    simp
  have hτne : τ ≠ 0 := by
    intro hz
    let p : K →* Multiplicative 𝔽₂ :=
      { toFun := fun z => Multiplicative.ofAdd ((e z).toAdd 1)
        map_one' := by rw [map_one e]; rfl
        map_mul' := by intro x y; rw [map_mul e]; rfl }
    have hp (u : Fin 2 → 𝔽₂) :
        p (e.symm (Multiplicative.ofAdd u)) = Multiplicative.ofAdd (u 1) := by
      change Multiplicative.ofAdd ((e (e.symm (Multiplicative.ofAdd u))).toAdd 1) = _
      rw [e.apply_symm_apply]
      rfl
    let L := p.ker.map K.subtype
    have hLK : L ≤ K := map_subtype_le p.ker
    let : L.Normal := normal_of_le_center (hLK.trans hcent)
    have hKL : K ≤ L := by
      change ⁅R, ⊤⁆ ⊔ normalClosure ((fun x : G => x ^ 2) '' (R : Set G)) ≤ L
      apply sup_le
      · apply commutator_le.mpr
        intro y hy x _
        let r : R := ⟨y, hy⟩
        refine ⟨e.symm (Multiplicative.ofAdd (c (w r) (v x))), ?_, hc r x⟩
        change p (e.symm (Multiplicative.ofAdd (c (w r) (v x)))) = Multiplicative.ofAdd 0
        rw [hp, hcoord₁]
      · apply normalClosure_le_normal
        rintro _ ⟨y, hy, rfl⟩
        let r : R := ⟨y, hy⟩
        refine ⟨e.symm (Multiplicative.ofAdd (s (w r))), ?_, hs r⟩
        change p (e.symm (Multiplicative.ofAdd (s (w r)))) = Multiplicative.ofAdd 0
        rw [hp]
        exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun hz (w r))
    let z : K := e.symm (Multiplicative.ofAdd (Pi.single 1 1))
    obtain ⟨y, hy, hyz⟩ := hKL z.property
    have he : y = z := Subtype.ext hyz
    subst y
    change p (e.symm (Multiplicative.ofAdd (Pi.single 1 1))) = Multiplicative.ofAdd 0 at hy
    rw [hp, Pi.single_eq_same] at hy
    exact one_ne_zero (Multiplicative.ofAdd.injective hy)
  obtain ⟨hsquare, hdiag⟩ := elementaryThirdLayer_pairing_square_relations e c s hc hs
  have hτcomm (x y : G) : τ (B x y) = 0 := by
    have h := congrFun (hsquare x y) 1
    change c (Q x) (v y) 1 = c (B x y) (v x) 1 + s (B x y) 1 at h
    change s (B x y) 1 = 0
    simpa only [hcoord₁, zero_add] using h.symm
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
      have h := congrFun (hdiag u) 0
      change c (Q u) (v u) 0 = 0 at h
      rw [hq]
      simpa only [hcoord₀] using h
    · intro x y
      obtain ⟨u, rfl⟩ := hv x
      obtain ⟨t, rfl⟩ := hv y
      have h := congrFun (hsquare u t) 0
      change c (Q u) (v t) 0 = c (B u t) (v u) 0 + s (B u t) 0 at h
      rw [hq, hβ]
      change a (v t) * b (Q u) = a (v u) * b (B u t) + s (B u t) 0
      simpa only [hcoord₀] using h
  exact ⟨s, hs, hτne, hτne_b, hτcomm⟩

end Erdos1160

/-- info: 'Erdos1160.elementaryThirdLayer_line_squareFunctional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryThirdLayer_line_squareFunctional
