module

public import Erdos1160.BinaryCoordinates
public import Erdos1160.ElementaryThirdLayerPairing
public import Erdos1160.ThirdLayerElementaryJacobi

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- A third layer of order four and exponent two admits two binary coordinates. -/
theorem exists_thirdLayer_binaryCoordinates_of_card_four {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 4)
    (hsq : ∀ a ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), a ^ 2 = 1) :
    Nonempty ((exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) ≃* Multiplicative (Fin 2 → ZMod 2)) := by
  let K := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
  have hsq' (a : K) : a ^ 2 = 1 := Subtype.ext (hsq a a.property)
  obtain ⟨d, ⟨e⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hsq'
  have h : 2 ^ d = 4 := by
    rw [← Nat.card_fin d, ← Nat.card_zmod (n := 2), ← Nat.card_fun]
    exact (Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd)).symm.trans hcard
  have hd : d = 2 := Nat.pow_right_injective (by decide : 1 < 2) h
  subst d
  exact ⟨e⟩

/-- Ambient commutators lie in the second exponent-two layer. -/
theorem commutator_mem_second_exponentTwoLayer {G : Type*} [Group G] (x y : G) :
    ⁅x, y⁆ ∈ exponentTwoLayer (⊤ : Subgroup G) :=
  mem_sup_left (commutator_mem_commutator (mem_top x) (mem_top y))

/-- Every vector representation of the third-layer commutator pairing
satisfies the Jacobi identity on group lifts. -/
theorem elementaryThirdLayer_pairing_jacobi {G B : Type*} [Group G] [AddCommGroup B] [Module (ZMod 2) B]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (y : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨y, mem_top y⟩)
    let w (a : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
    let b (x y : G) : W := w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩
    ∀ (e : K ≃* Multiplicative B) (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] B),
      (∀ (a : R) (y : G), ((e.symm (Multiplicative.ofAdd (c (w a) (v y)))) : G) = ⁅(a : G), y⁆) →
        ∀ x y z : G, c (b y z) (v x) + c (b x z) (v y) + c (b x y) (v z) = 0 := by
  dsimp only
  intro e c hc x y z
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let v (y : G) : ExponentTwoLayerSpace (⊤ : Subgroup G) :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨y, mem_top y⟩)
  let q := QuotientGroup.mk' (K.subgroupOf R)
  let w (a : R) : ExponentTwoLayerSpace R := Additive.ofMul (q a)
  let b (x y : G) := w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩
  let E : Multiplicative B →* G := K.subtype.comp e.symm.toMonoidHom
  let φ (a : B) := E (Multiplicative.ofAdd a)
  have hinj : Function.Injective φ := Subtype.val_injective.comp
    (e.symm.injective.comp Multiplicative.ofAdd.injective)
  have hadd (a b : B) : φ (a + b) = φ a * φ b := E.map_mul _ _
  have hzero : φ 0 = 1 := E.map_one
  have hc' (a : R) (y : G) : φ (c (w a) (v y)) = ⁅(a : G), y⁆ := hc a y
  have hflip (a d : G) : b a d = b d a := by
    let u : R := ⟨⁅a, d⁆, commutator_mem_second_exponentTwoLayer a d⟩
    let t : R := ⟨⁅d, a⁆, commutator_mem_second_exponentTwoLayer d a⟩
    have h : u = t⁻¹ := Subtype.ext (commutatorElement_inv d a).symm
    change Additive.ofMul (q u) = Additive.ofMul (q t)
    rw [h, map_inv]
    congr 1
    exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using exponentTwoLayerQuotient_sq R (q t))
  change c (b y z) (v x) + c (b x z) (v y) + c (b x y) (v z) = 0
  rw [hflip x z]
  apply hinj
  rw [hadd, hadd, hzero]
  simp only [b, hc']
  exact thirdLayer_commutator_jacobi_of_central_exponent_two hcent (square_eq_one_of_binaryCoordinates e) x y z

/-- A chosen scalar coordinate of an elementary third-layer commutator
pairing satisfies the Jacobi equations with the middle pair ordered as written. -/
theorem elementaryThirdLayer_coordinate_jacobi {G : Type*} [Group G] {m : ℕ} (i : Fin m)
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (y : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨y, mem_top y⟩)
    let w (a : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) a)
    let b (x y : G) : W := w ⟨⁅x, y⁆, commutator_mem_second_exponentTwoLayer x y⟩
    ∀ (e : K ≃* Multiplicative (Fin m → ZMod 2))
      (c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] (Fin m → ZMod 2)) (p : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2),
      (∀ a b, p a b = c a b i) →
      (∀ (a : R) (y : G), ((e.symm (Multiplicative.ofAdd (c (w a) (v y)))) : G) = ⁅(a : G), y⁆) →
        ∀ x y z : G, p (b y z) (v x) + p (b x z) (v y) + p (b x y) (v z) = 0 := by
  dsimp only
  intro e c p hp hc x y z
  rw [hp, hp, hp]
  exact congrFun (elementaryThirdLayer_pairing_jacobi hcent e c hc x y z) i

end Erdos1160

/-- info: 'Erdos1160.elementaryThirdLayer_pairing_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryThirdLayer_pairing_jacobi

/-- info: 'Erdos1160.elementaryThirdLayer_coordinate_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryThirdLayer_coordinate_jacobi
