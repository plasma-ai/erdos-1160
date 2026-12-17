module

public import Erdos1160.ElementaryThirdLayerRelations
public import Erdos1160.ElementaryThirdLayerSquareMap
public import Erdos1160.ThirdLayerElementarySquare

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- A vector commutator pairing and square map on the second layer satisfy
the square-commutator law and its diagonal identity. -/
theorem elementaryThirdLayer_pairing_square_relations {G B : Type*} [Group G] [AddCommGroup B]
    [Module (ZMod 2) B] :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (a : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
    let b (x y : G) : W := w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩
    let q (x : G) : W := w ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩
    ∀ (e : K ≃* Multiplicative B) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] B) (s : W →ₗ[ZMod 2] B),
      (∀ (a : R) (y : G), ((e.symm (Multiplicative.ofAdd (c (w a) (v y)))) : G) = ⁅(a : G), y⁆) →
      (∀ a : R, ((e.symm (Multiplicative.ofAdd (s (w a)))) : G) = (a : G) ^ 2) →
      (∀ x y : G, c (q x) (v y) = c (b x y) (v x) + s (b x y)) ∧
      (∀ x : G, c (q x) (v x) = 0) := by
  dsimp only
  intro e c s hc hs
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let v (x : G) : ExponentTwoLayerSpace (⊤ : Subgroup G) :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
  let w (a : R) : ExponentTwoLayerSpace R := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
  let b (x y : G) := w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩
  let q (x : G) := w ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩
  let E : Multiplicative B →* G := K.subtype.comp e.symm.toMonoidHom
  let φ (a : B) := E (Multiplicative.ofAdd a)
  have hinj : Function.Injective φ := Subtype.val_injective.comp
    (e.symm.injective.comp Multiplicative.ofAdd.injective)
  have hadd (a b : B) : φ (a + b) = φ a * φ b := E.map_mul _ _
  have hzero : φ 0 = 1 := E.map_one
  have hφ (a : R) (y : G) : φ (c (w a) (v y)) = ⁅(a : G), y⁆ := hc a y
  have hσ (a : R) : φ (s (w a)) = (a : G) ^ 2 := hs a
  constructor
  · intro x y
    change c (q x) (v y) = c (b x y) (v x) + s (b x y)
    apply hinj
    rw [hadd]
    simp only [q, b, hφ, hσ]
    exact thirdLayer_square_commutator_of_exponent_two (square_eq_one_of_binaryCoordinates e) x y
  · intro x
    change c (q x) (v x) = 0
    apply hinj
    rw [hzero]
    simp only [q, hφ]
    exact ((Commute.refl x).pow_left 2).commutator_eq

end Erdos1160

/-- info: 'Erdos1160.elementaryThirdLayer_pairing_square_relations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryThirdLayer_pairing_square_relations
