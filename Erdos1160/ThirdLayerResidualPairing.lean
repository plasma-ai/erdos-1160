module

public import Erdos1160.ExponentTwoLayerChildren

import Mathlib.LinearAlgebra.BilinearMap

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- If the second layer is abelian and its commutators with the inverse image
of a binary hyperplane are central of order at most two, they give a pairing
on the second quotient and the hyperplane whenever the third layer
centralizes that inverse image. -/
theorem exists_thirdLayer_residual_commutator_pairing {G : Type*} [Group G] {L : Subgroup G}
    (hcent : L ≤ center G) (e : L ≃* Multiplicative (ZMod 2)) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let qV (y : G) : V :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨y, mem_top y⟩)
    let qW (x : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) x)
    ∀ (a : V →ₗ[ZMod 2] ZMod 2),
      (∀ x y : R, Commute (x : G) (y : G)) →
      (∀ (x : R) (y : G), qV y ∈ a.ker → ⁅(x : G), y⁆ ∈ L) →
      (∀ (x : K) (y : G), qV y ∈ a.ker → Commute (x : G) y) →
      ∃ c : W →ₗ[ZMod 2] a.ker →ₗ[ZMod 2] ZMod 2,
        ∀ (x : R) (y : G) (hy : qV y ∈ a.ker),
          ((e.symm (Multiplicative.ofAdd (c (qW x) ⟨qV y, hy⟩))) : G) = ⁅(x : G), y⁆ := by
  intro R K V W qV qW a hR hk hK
  let P := Multiplicative (ZMod 2)
  let U := Multiplicative a.ker
  let q := (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))).comp
    (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm.toMonoidHom
  have hq : Function.Surjective q :=
    (QuotientGroup.mk'_surjective _).comp Subgroup.topEquiv.symm.surjective
  let H := (a.toAddMonoidHom.toMultiplicative.comp q).ker
  have hH (y : G) : y ∈ H ↔ qV y ∈ a.ker := Iff.rfl
  let p : H →* U :=
    { toFun := fun y => Multiplicative.ofAdd ⟨qV y, (hH y).mp y.property⟩
      map_one' := by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        exact congrArg Additive.ofMul q.map_one
      map_mul' y z := by
        apply Multiplicative.toAdd.injective
        apply Subtype.ext
        exact congrArg Additive.ofMul (q.map_mul y z) }
  have hp : Function.Surjective p := by
    intro u
    obtain ⟨y, hy⟩ := hq u.toAdd.val.toMul
    have hmem : qV y ∈ a.ker := by
      change Additive.ofMul (q y) ∈ a.ker
      rw [hy, ofMul_toMul]
      exact u.toAdd.property
    refine ⟨⟨y, (hH y).mpr hmem⟩, Multiplicative.toAdd.injective (Subtype.ext ?_)⟩
    exact congrArg Additive.ofMul hy
  let f (x : R) : H →* P :=
    { toFun := fun y => e ⟨⁅(x : G), (y : G)⁆, hk x y ((hH y).mp y.property)⟩
      map_one' := by
        rw [← e.map_one]
        exact congrArg e (Subtype.ext (commutatorElement_one_right (x : G)))
      map_mul' y z := by
        rw [← e.map_mul]
        apply congrArg e
        apply Subtype.ext
        change ⁅(x : G), (y : G) * (z : G)⁆ = ⁅(x : G), (y : G)⁆ * ⁅(x : G), (z : G)⁆
        have hc := mem_center_iff.mp (hcent (hk x z ((hH z).mp z.property))) (y : G)
        rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅(x : G), (y : G)⁆ _, hc]
        simp [mul_assoc] }
  have hker (x : R) : p.ker ≤ (f x).ker := by
    intro y hy
    have hqy : q y = 1 := congrArg (fun z : U => z.toAdd.val.toMul) hy
    let yTop : (⊤ : Subgroup G) := ⟨y, mem_top _⟩
    have hyR : (y : G) ∈ R :=
      (QuotientGroup.eq_one_iff (N := R.subgroupOf (⊤ : Subgroup G)) yTop).mp hqy
    change e ⟨_, _⟩ = 1
    rw [← e.map_one]
    exact congrArg e (Subtype.ext ((hR x ⟨y, hyR⟩).commutator_eq))
  let u := QuotientGroup.quotientKerEquivOfSurjective p hp
  let r (x : R) : U →* P :=
    (QuotientGroup.lift p.ker (f x) (fun _ h => hker x h)).comp u.symm.toMonoidHom
  have hr (x : R) (y : H) : r x (p y) = f x y := by
    change QuotientGroup.lift p.ker (f x) (fun _ h => hker x h)
      (u.symm (u (QuotientGroup.mk' p.ker y))) = _
    rw [u.symm_apply_apply]
    rfl
  let t : R →* (U →* P) :=
    { toFun := r
      map_one' := by
        apply MonoidHom.ext
        intro v
        obtain ⟨y, rfl⟩ := hp v
        change r 1 (p y) = 1
        rw [hr, ← e.map_one]
        exact congrArg e (Subtype.ext (commutatorElement_one_left (y : G)))
      map_mul' x z := by
        apply MonoidHom.ext
        intro v
        obtain ⟨y, rfl⟩ := hp v
        change r (x * z) (p y) = r x (p y) * r z (p y)
        rw [hr, hr, hr]
        change e ⟨_, _⟩ = e ⟨_, _⟩ * e ⟨_, _⟩
        rw [← e.map_mul]
        apply congrArg e
        apply Subtype.ext
        change ⁅(x : G) * (z : G), (y : G)⁆ = ⁅(x : G), (y : G)⁆ * ⁅(z : G), (y : G)⁆
        have hc := mem_center_iff.mp (hcent (hk z y ((hH y).mp y.property)))
        rw [commutatorElement_mul_left_eq_conj_mul, hc (x : G), mul_inv_cancel_right, hc] }
  have ht : K.subgroupOf R ≤ t.ker := by
    intro x hx
    apply MonoidHom.ext
    intro v
    obtain ⟨y, rfl⟩ := hp v
    change r x (p y) = 1
    rw [hr, ← e.map_one]
    exact congrArg e (Subtype.ext ((hK ⟨x, hx⟩ y ((hH y).mp y.property)).commutator_eq))
  let m := QuotientGroup.lift (K.subgroupOf R) t ht
  let g (x : W) : a.ker →+ ZMod 2 :=
    { toFun := fun y => (m x.toMul (Multiplicative.ofAdd y)).toAdd
      map_zero' := by
        change (m x.toMul 1).toAdd = 0
        rw [map_one]
        rfl
      map_add' y z := by
        change (m x.toMul ((Multiplicative.ofAdd y : U) * Multiplicative.ofAdd z)).toAdd = _
        rw [map_mul]
        rfl }
  let b : W →+ (a.ker →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun x => (g x).toZModLinearMap 2
      map_zero' := by
        apply LinearMap.ext
        intro y
        change (m 1 (Multiplicative.ofAdd y)).toAdd = 0
        rw [map_one]
        rfl
      map_add' := by
        intro x z
        apply LinearMap.ext
        intro y
        change (m (x.toMul * z.toMul) (Multiplicative.ofAdd y)).toAdd = _
        rw [map_mul]
        rfl }
  refine ⟨b.toZModLinearMap 2, fun x y hy => ?_⟩
  let y' : H := ⟨y, (hH y).mpr hy⟩
  change ((e.symm (r x (p y'))) : G) = _
  rw [hr]
  change ((e.symm (e ⟨_, _⟩)) : G) = _
  rw [e.symm_apply_apply]

end Erdos1160

/-- info: 'Erdos1160.exists_thirdLayer_residual_commutator_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_thirdLayer_residual_commutator_pairing
