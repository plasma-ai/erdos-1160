module

public import Erdos1160.SecondLayerSquareMap
import Erdos1160.HigmanJacobiCommonOutput

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- A scalar functional on the second layer cannot carry both independent input directions
of a factored third-layer commutator pairing. -/
theorem thirdLayer_common_output_eq_zero {G Z : Type*} [Group G]
    [AddCommGroup Z] [Module (ZMod 2) Z]
    (φ : Multiplicative Z →* G) (hφ : Function.Injective φ) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ (a : V →ₗ[ZMod 2] Z) (b : W →ₗ[ZMod 2] ZMod 2),
      (∀ (y : R) (x : G), φ (Multiplicative.ofAdd (b (w y) • a (v x))) = ⁅(y : G), x⁆) →
      ∀ {u t : V}, a u ≠ 0 → a t ≠ 0 → a (u + t) ≠ 0 → b = 0 := by
  dsimp only
  intro a b hc u t hu ht hut
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let v (x : G) : V := Additive.ofMul (qV ⟨x, mem_top x⟩)
  let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
  obtain ⟨q, β, hq, _, _, hquad, hspan⟩ := exists_secondLayer_square_polarization G
  have hdiag (x : V) : b (q x) • a x = 0 := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) x.toMul
    have hx : v g = x := by
      change Additive.ofMul (qV g) = x
      rw [hg, ofMul_toMul]
    rw [← hx, hq]
    let r : R := ⟨(g : G) ^ 2, square_mem_exponentTwoLayer (mem_top (g : G))⟩
    apply Multiplicative.ofAdd.injective
    apply hφ
    change φ (Multiplicative.ofAdd (b (w r) • a (v g))) = φ 1
    rw [hc, map_one]
    exact ((Commute.refl (g : G)).pow_left 2).commutator_eq
  have hspan' : Submodule.span (ZMod 2) (Set.range q ∪ Set.range (fun p : V × V => β p.1 p.2)) = ⊤ :=
    top_unique (by rw [← hspan]; exact Submodule.span_mono Set.subset_union_left)
  exact Higman.common_output_eq_zero_of_diagonal a b q β hquad hdiag hspan' hu ht hut

end Erdos1160

/-- info: 'Erdos1160.thirdLayer_common_output_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.thirdLayer_common_output_eq_zero
