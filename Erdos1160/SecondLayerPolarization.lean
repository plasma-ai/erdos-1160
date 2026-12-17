module

public import Erdos1160.ThirdLayerCommutatorIdentities

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- The ambient commutator descends to an alternating bilinear map into the
second exponent-two layer modulo the third. -/
theorem exists_secondLayer_polarization (G : Type*) [Group G] :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let v (y : G) : ExponentTwoLayerSpace (⊤ : Subgroup G) :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨y, mem_top y⟩)
    let w (x : R) : ExponentTwoLayerSpace R :=
      Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) x)
    ∃ β : ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2]
        ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2] ExponentTwoLayerSpace R,
      (∀ x : ExponentTwoLayerSpace (⊤ : Subgroup G), β x x = 0) ∧
      (∀ x y : G, β (v x) (v y) = w ⟨⁅x, y⁆, ambient_commutator_mem_second x y⟩) := by
  dsimp only
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerQuotient (⊤ : Subgroup G)
  let W := ExponentTwoLayerQuotient R
  let H := G ⧸ K
  let q := QuotientGroup.mk' K
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let qW := QuotientGroup.mk' (K.subgroupOf R)
  let M := R.map q
  let f : R →* M := (q.comp R.subtype).codRestrict M (fun x => mem_map_of_mem q x.property)
  have hf : Function.Surjective f := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hker : K.subgroupOf R = f.ker := by
    ext x
    change (x : G) ∈ K ↔ f x = 1
    have hk : (x : G) ∈ K ↔ (x : G) ∈ q.ker := by rw [show q.ker = K from QuotientGroup.ker_mk' K]
    exact hk.trans ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
  let e : W ≃* M := QuotientGroup.liftEquiv (K.subgroupOf R) hf hker
  let E : W →* H := M.subtype.comp e.toMonoidHom
  have hE : Function.Injective E := Subtype.val_injective.comp e.injective
  have hq (x : R) : E (qW x) = q x := rfl
  let b (x y : G) : W := qW ⟨⁅x, y⁆, ambient_commutator_mem_second x y⟩
  have hb (x y : G) : E (b x y) = ⁅q x, q y⁆ := by
    rw [show b x y = qW ⟨⁅x, y⁆, ambient_commutator_mem_second x y⟩ from rfl, hq, map_commutatorElement]
  have hcent : M ≤ center H := exponentTwoLayer_quotient_central R
  have hM : ⁅(⊤ : Subgroup H), ⊤⁆ ≤ M := by
    apply commutator_le.mpr
    intro a _ c _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K c
    rw [← map_commutatorElement]
    exact mem_map_of_mem q (ambient_commutator_mem_second x y)
  let bRight (x : G) : G →* W :=
    { toFun := b x
      map_one' := hE (by rw [hb, map_one q, commutatorElement_one_right, map_one E])
      map_mul' := fun y z => hE (by
        rw [hb, map_mul q, map_mul E, hb, hb]
        exact (centralCommutatorRight hcent hM ⟨q x, mem_top _⟩).map_mul (q y) (q z)) }
  have hLeft (x y z : G) : b (x * y) z = b x z * b y z := hE (by
    rw [hb, map_mul q, map_mul E, hb, hb]
    exact (centralCommutatorLeft hcent hM (q z)).map_mul ⟨q x, mem_top _⟩ ⟨q y, mem_top _⟩)
  have hkillLeft (x y : G) (hx : x ∈ R) : b x y = 1 := hE (by
    rw [hb, map_one E]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      ((mem_center_iff.mp (hcent (mem_map_of_mem q hx)) (q y)).symm))
  have hkillRight (x y : G) (hy : y ∈ R) : b x y = 1 := hE (by
    rw [hb, map_one E]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_center_iff.mp (hcent (mem_map_of_mem q hy)) (q x)))
  let r (x : (⊤ : Subgroup G)) : V →* W := QuotientGroup.lift (R.subgroupOf (⊤ : Subgroup G))
    ((bRight x).comp (⊤ : Subgroup G).subtype) (fun y hy => hkillRight x y hy)
  have hr (x y : (⊤ : Subgroup G)) : r x (qV y) = b x y := rfl
  let t : (⊤ : Subgroup G) →* (V →* W) :=
    { toFun := r
      map_one' := by
        apply MonoidHom.ext
        intro y
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) y
        change r 1 (qV y) = 1
        rw [hr]
        exact hE (by rw [hb, Subgroup.coe_one, map_one q, commutatorElement_one_left, map_one E])
      map_mul' := by
        intro x z
        apply MonoidHom.ext
        intro y
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) y
        change r (x * z) (qV y) = r x (qV y) * r z (qV y)
        rw [hr, hr, hr]
        exact hLeft x z y }
  have ht : R.subgroupOf (⊤ : Subgroup G) ≤ t.ker := by
    intro x hx
    change t x = 1
    apply MonoidHom.ext
    intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) y
    change r x (qV y) = 1
    rw [hr]
    exact hkillLeft x y hx
  let m : V →* (V →* W) := QuotientGroup.lift (R.subgroupOf (⊤ : Subgroup G)) t ht
  let a : ExponentTwoLayerSpace (⊤ : Subgroup G) →+ (ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2]
      ExponentTwoLayerSpace R) :=
    { toFun := fun x => ((m x.toMul).toAdditive).toZModLinearMap 2
      map_zero' := by
        apply LinearMap.ext
        intro y
        change Additive.ofMul (m 1 y.toMul) = 0
        rw [map_one]
        rfl
      map_add' := by
        intro x z
        apply LinearMap.ext
        intro y
        change Additive.ofMul (m (x.toMul * z.toMul) y.toMul) =
          Additive.ofMul (m x.toMul y.toMul * m z.toMul y.toMul)
        rw [map_mul]
        rfl }
  let β := a.toZModLinearMap 2
  have hβ (x y : (⊤ : Subgroup G)) : β (Additive.ofMul (qV x)) (Additive.ofMul (qV y)) =
      Additive.ofMul (b x y) := rfl
  refine ⟨β, ?_, fun x y => hβ ⟨x, mem_top x⟩ ⟨y, mem_top y⟩⟩
  intro x
  obtain ⟨x', hx⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) x.toMul
  have h : Additive.ofMul (qV x') = x := by rw [hx, ofMul_toMul]
  rw [← h, hβ]
  change Additive.ofMul (b (x' : G) (x' : G)) = Additive.ofMul 1
  congr 1
  exact hE (by rw [hb, commutatorElement_self, map_one E])

end Erdos1160

/-- info: 'Erdos1160.exists_secondLayer_polarization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_secondLayer_polarization
