module

public import Erdos1160.ExponentTwoLayerChildren
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- Every normal subgroup of order two is central. -/
theorem normal_card_two_le_center {G : Type*} [Group G] (K : Subgroup G) [K.Normal]
    (hK : Nat.card K = 2) : K ≤ center G := by
  intro x hx
  apply mem_center_iff.mpr
  intro g
  let u : K := ⟨x, hx⟩
  by_cases hu : u = 1
  · have he : x = 1 := congrArg Subtype.val hu
    rw [he, mul_one, one_mul]
  let v : K := ⟨g * x * g⁻¹, (inferInstance : K.Normal).conj_mem x hx g⟩
  have hv : v ≠ 1 := by
    intro hv
    apply hu
    apply Subtype.ext
    have he : g * x * g⁻¹ = 1 := congrArg Subtype.val hv
    apply mul_left_cancel (a := g)
    calc
      g * x = (g * x * g⁻¹) * g := by simp [mul_assoc]
      _ = g * 1 := by rw [he, one_mul, mul_one]
  obtain ⟨_, _, huniq⟩ := (Nat.card_eq_two_iff' (1 : K)).mp hK
  have he := (huniq v hv).trans (huniq u hu).symm
  calc
    g * x = (g * x * g⁻¹) * g := by simp [mul_assoc]
    _ = x * g := congrArg (fun z : K => (z : G) * g) he

/-- If the third exponent-two layer has order two, the commutator of a lift
from the second layer and a lift from the ambient layer is a binary bilinear pairing. -/
theorem exists_thirdLayer_commutator_pairing {G : Type*} [Group G]
    (hP3 : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    ∃ (e : K ≃* Multiplicative (ZMod 2))
      (c : ExponentTwoLayerSpace R →ₗ[ZMod 2] ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2] ZMod 2),
      ∀ (x : R) (y : G),
        ((e.symm (Multiplicative.ofAdd (c
          (Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) x))
          (Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨y, mem_top y⟩))))) : G) =
        ⁅(x : G), y⁆ := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerQuotient (⊤ : Subgroup G)
  let W := ExponentTwoLayerQuotient R
  let B := Multiplicative (ZMod 2)
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let qW := QuotientGroup.mk' (K.subgroupOf R)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB : Nat.card B = 2 := Nat.card_zmod 2
  let e : K ≃* B := mulEquivOfPrimeCardEq hP3 hB
  have hcent : K ≤ center G := normal_card_two_le_center K hP3
  have hR : ⁅R, ⊤⁆ ≤ K := le_sup_left
  let f (x : R) : G →* B := e.toMonoidHom.comp
    ((centralCommutatorRight hcent hR x).codRestrict K
      (fun y => hR (commutator_mem_commutator x.property (mem_top y))))
  have hker (x : R) : R ≤ (f x).ker := exponentTwoLayer_top_le_ker (f x)
    (fun y z => Commute.all (f x y) (f x z))
    (fun y => (congrArg (fun k : ℕ => f x y ^ k) hB.symm).trans pow_card_eq_one')
  let r (x : R) : V →* B := QuotientGroup.lift (R.subgroupOf (⊤ : Subgroup G))
    ((f x).comp (⊤ : Subgroup G).subtype) (fun _ hy => hker x hy)
  have hr (x : R) (y : (⊤ : Subgroup G)) : r x (qV y) = f x y := rfl
  let t : R →* (V →* B) :=
    { toFun := r
      map_one' := by
        apply MonoidHom.ext
        intro y
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) y
        change r (1 : R) (qV y) = 1
        rw [hr]
        have h : ⁅((1 : R) : G), (y : G)⁆ = 1 := commutatorElement_one_left _
        change e ⟨_, _⟩ = 1
        rw [← map_one e]
        exact congrArg e (Subtype.ext h)
      map_mul' := by
        intro x z
        apply MonoidHom.ext
        intro y
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) y
        change r (x * z) (qV y) = r x (qV y) * r z (qV y)
        rw [hr, hr, hr]
        have h := (centralCommutatorLeft hcent hR (y : G)).map_mul x z
        change e ⟨_, _⟩ = e ⟨_, _⟩ * e ⟨_, _⟩
        rw [← map_mul e]
        exact congrArg e (Subtype.ext h) }
  have ht : K.subgroupOf R ≤ t.ker := by
    intro x hx
    change t x = 1
    apply MonoidHom.ext
    intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) y
    change r x (qV y) = 1
    rw [hr]
    have h : ⁅(x : G), (y : G)⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
      ((mem_center_iff.mp (hcent hx) (y : G)).symm)
    change e ⟨_, _⟩ = 1
    rw [← map_one e]
    exact congrArg e (Subtype.ext h)
  let m : W →* (V →* B) := QuotientGroup.lift (K.subgroupOf R) t ht
  let a (x : W) : ExponentTwoLayerSpace (⊤ : Subgroup G) →+ ZMod 2 :=
    { toFun := fun y => (m x y.toMul).toAdd
      map_zero' := by
        change (m x 1).toAdd = 0
        rw [map_one]
        rfl
      map_add' := by
        intro y z
        change (m x (y.toMul * z.toMul)).toAdd = (m x y.toMul).toAdd + (m x z.toMul).toAdd
        rw [map_mul]
        rfl }
  let b : ExponentTwoLayerSpace R →+ (ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun x => (a x.toMul).toZModLinearMap 2
      map_zero' := by
        apply LinearMap.ext
        intro y
        change (m 1 y.toMul).toAdd = 0
        rw [map_one]
        rfl
      map_add' := by
        intro x z
        apply LinearMap.ext
        intro y
        change (m (x.toMul * z.toMul) y.toMul).toAdd =
          (m x.toMul y.toMul).toAdd + (m z.toMul y.toMul).toAdd
        rw [map_mul]
        rfl }
  refine ⟨e, b.toZModLinearMap 2, ?_⟩
  intro x y
  have hm : m (qW x) = r x := rfl
  change ((e.symm (m (qW x) (qV ⟨y, mem_top y⟩))) : G) = _
  rw [hm, hr]
  change ((e.symm (e ⟨_, _⟩)) : G) = _
  rw [e.symm_apply_apply]
  rfl

end Erdos1160

/-- info: 'Erdos1160.exists_thirdLayer_commutator_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_thirdLayer_commutator_pairing
