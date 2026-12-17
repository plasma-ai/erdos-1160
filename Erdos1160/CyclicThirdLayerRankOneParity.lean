module

public import Erdos1160.CyclicThirdLayerPairing
import Erdos1160.SecondLayerSquareMap

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- In a cyclic order-four third layer with rank-one action, a square parity
functional killing ambient commutators is distinct from the lower action functional. -/
theorem cyclicThirdLayer_rankOne_squareParity_ne {G : Type*} [Group G] :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (e : K ≃* Multiplicative (ZMod 4)) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2)
      (a : V →ₗ[ZMod 2] ZMod 2) (b τ : W →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G),
        ((e.symm (Multiplicative.ofAdd ((2 * (c (w y) (v x)).val : ℕ) : ZMod 4))) : G) = ⁅(y : G), x⁆) →
      (∀ z t, c z t = a t * b z) →
      (∀ x y : G, τ (w ⟨⁅x, y⁆, mem_sup_left (commutator_mem_commutator (mem_top x) (mem_top y))⟩) = 0) →
      a ≠ 0 → b ≠ 0 → τ ≠ b := by
  dsimp only
  intro e c a b τ hc hfac hτ ha hb heq
  subst τ
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let v (x : G) : V := Additive.ofMul (qV ⟨x, mem_top x⟩)
  let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  obtain ⟨q, β, hq, hβ, _, hquad, hspan⟩ := exists_secondLayer_square_polarization G
  have hv : Function.Surjective v := by
    intro x
    obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) x.toMul
    refine ⟨y, ?_⟩
    change Additive.ofMul (qV y) = x
    rw [hy, ofMul_toMul]
  have hbβ (x y : V) : b (β x y) = 0 := by
    obtain ⟨u, rfl⟩ := hv x
    obtain ⟨t, rfl⟩ := hv y
    rw [hβ]
    exact hτ u t
  have hadd (x y : V) : b (q (x + y)) = b (q x) + b (q y) := by
    rw [hquad, map_add b, map_add b, hbβ, add_zero]
  have hbit : ∀ z : ZMod 2, ((2 * z.val : ℕ) : ZMod 4) = 0 → z = 0 := by decide +kernel
  have hdiag (x : V) : a x * b (q x) = 0 := by
    obtain ⟨u, rfl⟩ := hv x
    let r : R := ⟨u ^ 2, square_mem_exponentTwoLayer (mem_top u)⟩
    rw [hq]
    change a (v u) * b (w r) = 0
    rw [← hfac]
    apply hbit
    have h := hc r u
    have hcomm : ⁅(r : G), u⁆ = 1 := ((Commute.refl u).pow_left 2).commutator_eq
    rw [hcomm] at h
    have he : e.symm (Multiplicative.ofAdd ((2 * (c (w r) (v u)).val : ℕ) : ZMod 4)) = (1 : K) :=
      Subtype.ext h
    have h' := congrArg e he
    rw [e.apply_symm_apply, map_one] at h'
    exact Multiplicative.ofAdd.injective h'
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide +kernel
  have haone : ∃ y, a y = 1 := by
    by_contra h
    apply ha
    apply LinearMap.ext
    intro y
    exact (hcases (a y)).resolve_right fun hy => h ⟨y, hy⟩
  obtain ⟨y, hy⟩ := haone
  have hbq_one (x : V) (hx : a x = 1) : b (q x) = 0 := by
    simpa only [hx, one_mul] using hdiag x
  have hbq (x : V) : b (q x) = 0 := by
    rcases hcases (a x) with hx | hx
    · have hxy : a (x + y) = 1 := by rw [map_add, hx, hy, zero_add]
      have h := hadd x y
      rw [hbq_one (x + y) hxy, hbq_one y hy, add_zero] at h
      exact h.symm
    · exact hbq_one x hx
  apply hb
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  exact LinearMap.mem_ker.mpr (hbq x)

end Erdos1160

/-- info: 'Erdos1160.cyclicThirdLayer_rankOne_squareParity_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cyclicThirdLayer_rankOne_squareParity_ne
