module

public import Erdos1160.ElementaryThirdLayerPairingSquareCoverage
import Erdos1160.SecondLayerSquareMap
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The square quotient of a central third layer with common input

The mixed commutators and the squares modulo their image give independent linear
coordinates on the second exponent-two layer.
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

local notation "𝔽₂" => ZMod 2

private theorem binary_value_cases : ∀ z : 𝔽₂, z = 0 ∨ z = 1 := by decide +kernel

private theorem functional_eq_zero_of_common_input_diagonal {V W : Type*}
    [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup W] [Module 𝔽₂ W]
    (a : V →ₗ[𝔽₂] 𝔽₂) (ha : a ≠ 0) (r : W →ₗ[𝔽₂] 𝔽₂)
    (q : V → W) (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] W)
    (hquad : ∀ x y, q (x + y) = q x + q y + β x y)
    (hspan : Submodule.span 𝔽₂ (Set.range q) = ⊤)
    (hdiag : ∀ x, a x * r (q x) = 0) (hcomm : ∀ x y, r (β x y) = 0) : r = 0 := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.mp ha
  have hu₁ : a u = 1 := (binary_value_cases (a u)).resolve_left hu
  have hzero_of_one (x : V) (hx : a x = 1) : r (q x) = 0 := by
    simpa only [hx, one_mul] using hdiag x
  have hzero (x : V) : r (q x) = 0 := by
    rcases binary_value_cases (a x) with hx | hx
    · have hx₁ : a (x + u) = 1 := by rw [map_add, hx, hu₁, zero_add]
      have h := hzero_of_one (x + u) hx₁
      rwa [hquad, map_add, map_add, hzero_of_one u hu₁, hcomm, add_zero, add_zero] at h
    · exact hzero_of_one x hx
  have hle : Submodule.span 𝔽₂ (Set.range q) ≤ r.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (hzero x)
  rw [hspan] at hle
  exact LinearMap.ker_eq_top.mp (top_unique hle)

/-- For a common-input pairing with nonzero upper functional, the mixed action
and the square modulo the action image can be prescribed independently. The
square modulo the action image vanishes on every projected ambient commutator.
Both the mixed and square coordinates vanish on projected commutators of
elements in the kernel of the upper functional. -/
theorem elementaryThirdLayer_commonInput_squareQuotient {G Y : Type*}
    [Group G] [AddCommGroup Y] [Module 𝔽₂ Y]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative Y) (c : W →ₗ[𝔽₂] V →ₗ[𝔽₂] Y) (s : W →ₗ[𝔽₂] Y)
      (a : V →ₗ[𝔽₂] 𝔽₂) (b : W →ₗ[𝔽₂] Y),
      (∀ (y : R) (x : G), ((e.symm (Multiplicative.ofAdd (c (w y) (v x)))) : G) = ⁅(y : G), x⁆) →
      (∀ y : R, ((e.symm (Multiplicative.ofAdd (s (w y)))) : G) = (y : G) ^ 2) →
      a ≠ 0 → (∀ u t, c u t = a t • b u) →
      let τ := b.range.mkQ.comp s
      Function.Surjective (b.rangeRestrict.prod τ) ∧
        (∀ x y : G, τ (w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩) = 0) ∧
        ∀ x y : G, a (v x) = 0 → a (v y) = 0 →
          let p := w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩
          b p = 0 ∧ s p = 0 := by
  dsimp only
  intro e c s a b hc hs ha hfac
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let v (x : G) : V := Additive.ofMul (qV ⟨x, mem_top x⟩)
  let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  let P (x y : G) : W := w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩
  let Q (x : G) : W := w ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩
  let B := b.range
  let τ := B.mkQ.comp s
  have hB (u : W) (t : V) : B.mkQ (c u t) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, hfac]
    exact B.smul_mem _ (LinearMap.mem_range_self b u)
  obtain ⟨hsquare, hdiag⟩ := elementaryThirdLayer_pairing_square_relations e c s hc hs
  have hτcomm (x y : G) : τ (P x y) = 0 := by
    have h := congrArg B.mkQ (hsquare x y)
    change B.mkQ (c (Q x) (v y)) = B.mkQ (c (P x y) (v x) + s (P x y)) at h
    rw [map_add, hB, hB, zero_add] at h
    exact h.symm
  obtain ⟨q, β, hq, hβ, _, hquad, hspan⟩ := exists_secondLayer_square_polarization G
  have hv : Function.Surjective v := by
    intro u
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) u.toMul
    refine ⟨x, ?_⟩
    change Additive.ofMul (qV x) = u
    rw [hx, ofMul_toMul]
  have hlaw (u t : V) : a t • b (q u) = a u • b (β u t) + s (β u t) := by
    obtain ⟨x, rfl⟩ := hv u
    obtain ⟨y, rfl⟩ := hv t
    rw [hq, hβ, ← hfac (Q x) (v y), ← hfac (P x y) (v x)]
    exact hsquare x y
  have hstrict (u t : V) (hu : a u = 0) (ht : a t = 0) :
      b (β u t) = 0 ∧ s (β u t) = 0 := by
    obtain ⟨u₀, hu₀⟩ := DFunLike.ne_iff.mp ha
    have hu₁ : a u₀ = 1 := (binary_value_cases (a u₀)).resolve_left hu₀
    have hqB (x : V) (hx : a x = 0) : b (q x) = s (β x u₀) := by
      simpa only [hx, hu₁, one_smul, zero_smul, zero_add] using hlaw x u₀
    constructor
    · have hw := hqB (u + t) (by simp only [map_add, hu, ht, add_zero])
      rw [hquad] at hw
      simp only [map_add, LinearMap.add_apply] at hw
      rw [← hqB u hu, ← hqB t ht] at hw
      exact add_left_cancel (hw.trans (add_zero _).symm)
    · simpa only [hu, ht, zero_smul, zero_add] using (hlaw u t).symm
  have hstrictG (x y : G) (hx : a (v x) = 0) (hy : a (v y) = 0) :
      b (P x y) = 0 ∧ s (P x y) = 0 := by
    have h := hstrict (v x) (v y) hx hy
    rwa [hβ] at h
  refine ⟨?_, hτcomm, hstrictG⟩
  let f := b.rangeRestrict.prod τ
  change Function.Surjective f
  by_contra hsurj
  have hlt : f.range < ⊤ := lt_top_iff_ne_top.mpr fun h => hsurj (LinearMap.range_eq_top.mp h)
  obtain ⟨L, hL, hf⟩ := Submodule.exists_le_ker_of_lt_top f.range hlt
  let μ := L.comp (LinearMap.inl 𝔽₂ B (Y ⧸ B))
  let ν := L.comp (LinearMap.inr 𝔽₂ B (Y ⧸ B))
  let ℓ := ν.comp B.mkQ
  let r := μ.comp b.rangeRestrict
  have hsum (u : W) : r u + ℓ (s u) = 0 := by
    change L (b.rangeRestrict u, 0) + L (0, τ u) = 0
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact hf (LinearMap.mem_range_self f u)
  have hr : r = 0 := by
    apply functional_eq_zero_of_common_input_diagonal a ha r q β hquad hspan
    · intro u
      obtain ⟨x, rfl⟩ := hv u
      have h : a (v x) • b.rangeRestrict (q (v x)) = 0 := by
        apply Subtype.ext
        change a (v x) • b (q (v x)) = 0
        rw [hq, ← hfac]
        exact hdiag x
      simpa only [r, LinearMap.comp_apply, map_smul, map_zero, smul_eq_mul] using congrArg μ h
    · intro u t
      obtain ⟨x, rfl⟩ := hv u
      obtain ⟨y, rfl⟩ := hv t
      rw [hβ]
      have h := hsum (P x y)
      change r (P x y) + ν (τ (P x y)) = 0 at h
      rwa [hτcomm, map_zero, add_zero] at h
  have hℓ : ℓ = 0 := by
    apply elementaryThirdLayer_functional_eq_zero_of_annihilate_pairing_square hcent e c s hc hs ℓ
    · intro u t
      change ν (B.mkQ (c u t)) = 0
      rw [hB, map_zero]
    · intro u
      have h := hsum u
      rwa [hr, LinearMap.zero_apply, zero_add] at h
  apply hL
  apply LinearMap.ext
  rintro ⟨z, t⟩
  obtain ⟨u, rfl⟩ := b.surjective_rangeRestrict z
  obtain ⟨y, rfl⟩ := B.mkQ_surjective t
  have hleft : L (b.rangeRestrict u, 0) = 0 := DFunLike.congr_fun hr u
  have hright : L (0, B.mkQ y) = 0 := DFunLike.congr_fun hℓ y
  change L (b.rangeRestrict u, B.mkQ y) = 0
  calc
    _ = L ((b.rangeRestrict u, 0) + (0, B.mkQ y)) := by
      rw [Prod.mk_add_mk, add_zero, zero_add]
    _ = 0 := by rw [map_add, hleft, hright, zero_add]

end Erdos1160

/-- info: 'Erdos1160.elementaryThirdLayer_commonInput_squareQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryThirdLayer_commonInput_squareQuotient
