module

public import Erdos1160.ElementaryThirdLayerSquareRelations
import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

local notation "𝔽₂" => ZMod 2

/-- A functional on the central third layer vanishes if it kills both the
commutator coordinates and the square coordinates from the second layer. -/
theorem elementaryThirdLayer_functional_eq_zero_of_annihilate_pairing_square
    {G B : Type*} [Group G] [AddCommGroup B] [Module 𝔽₂ B]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (a : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
    ∀ (e : K ≃* Multiplicative B) (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] B) (s : W →ₗ[𝔽₂] B),
      (∀ (a : R) (y : G), ((e.symm (Multiplicative.ofAdd (c (w a) (v y)))) : G) = ⁅(a : G), y⁆) →
      (∀ a : R, ((e.symm (Multiplicative.ofAdd (s (w a)))) : G) = (a : G) ^ 2) →
      ∀ ℓ : B →ₗ[𝔽₂] 𝔽₂, (∀ u t, ℓ (c u t) = 0) → (∀ u, ℓ (s u) = 0) → ℓ = 0 := by
  dsimp only
  intro e c s hc hs ℓ hℓc hℓs
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let v (x : G) : ExponentTwoLayerSpace (⊤ : Subgroup G) :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let w (a : R) : ExponentTwoLayerSpace R := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
  let p : K →* Multiplicative 𝔽₂ := ℓ.toAddMonoidHom.toMultiplicative.comp e.toMonoidHom
  have hp (u : B) : p (e.symm (Multiplicative.ofAdd u)) = Multiplicative.ofAdd (ℓ u) := by
    change Multiplicative.ofAdd (ℓ (e (e.symm (Multiplicative.ofAdd u))).toAdd) = _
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
      let a : R := ⟨y, hy⟩
      refine ⟨e.symm (Multiplicative.ofAdd (c (w a) (v x))), ?_, hc a x⟩
      change p (e.symm (Multiplicative.ofAdd (c (w a) (v x)))) = Multiplicative.ofAdd 0
      rw [hp, hℓc]
    · apply normalClosure_le_normal
      rintro _ ⟨y, hy, rfl⟩
      let a : R := ⟨y, hy⟩
      refine ⟨e.symm (Multiplicative.ofAdd (s (w a))), ?_, hs a⟩
      change p (e.symm (Multiplicative.ofAdd (s (w a)))) = Multiplicative.ofAdd 0
      rw [hp, hℓs]
  have hpz (z : K) : p z = 1 := by
    obtain ⟨y, hy, hyz⟩ := hKL z.property
    have he : y = z := Subtype.ext hyz
    change p y = 1 at hy
    exact (congrArg p he).symm.trans hy
  apply LinearMap.ext
  intro u
  change ℓ u = 0
  exact Multiplicative.ofAdd.injective ((hp u).symm.trans (hpz _))

/-- The commutator and square coordinates from the second layer span the
central third layer. -/
theorem elementaryThirdLayer_pairing_square_span_eq_top
    {G B : Type*} [Group G] [AddCommGroup B] [Module 𝔽₂ B]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (a : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
    ∀ (e : K ≃* Multiplicative B) (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] B) (s : W →ₗ[𝔽₂] B),
      (∀ (a : R) (y : G), ((e.symm (Multiplicative.ofAdd (c (w a) (v y)))) : G) = ⁅(a : G), y⁆) →
      (∀ a : R, ((e.symm (Multiplicative.ofAdd (s (w a)))) : G) = (a : G) ^ 2) →
      Submodule.span 𝔽₂ (Set.range (fun p : W × V => c p.1 p.2) ∪ Set.range s) = ⊤ := by
  dsimp only
  intro e c s hc hs
  by_contra hne
  obtain ⟨ℓ, hℓ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  apply hℓ
  apply elementaryThirdLayer_functional_eq_zero_of_annihilate_pairing_square hcent e c s hc hs ℓ
  · intro u t
    exact hle (Submodule.subset_span (Set.mem_union_left _ ⟨(u, t), rfl⟩))
  · intro u
    exact hle (Submodule.subset_span (Set.mem_union_right _ ⟨u, rfl⟩))

end Erdos1160

/-- info: 'Erdos1160.elementaryThirdLayer_functional_eq_zero_of_annihilate_pairing_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryThirdLayer_functional_eq_zero_of_annihilate_pairing_square

/-- info: 'Erdos1160.elementaryThirdLayer_pairing_square_span_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryThirdLayer_pairing_square_span_eq_top
