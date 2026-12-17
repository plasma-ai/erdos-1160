module

public import Erdos1160.ThirdLayerCommutatorIdentities

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- The scalar commutator pairing and the square on the second layer satisfy
Jacobi and the square-commutator identity on ambient lifts. -/
theorem exists_thirdLayer_scalar_relations {G : Type*} [Group G]
    (hP3 : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let v (y : G) : ExponentTwoLayerSpace (⊤ : Subgroup G) :=
      Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨y, mem_top y⟩)
    let w (x : R) : ExponentTwoLayerSpace R :=
      Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) x)
    let b (x y : G) := w ⟨⁅x, y⁆, ambient_commutator_mem_second x y⟩
    let q (x : G) := w ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩
    ∃ (e : K ≃* Multiplicative (ZMod 2))
      (c : ExponentTwoLayerSpace R →ₗ[ZMod 2] ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2] ZMod 2)
      (s : ExponentTwoLayerSpace R →ₗ[ZMod 2] ZMod 2),
      (∀ (x : R) (y : G), ((e.symm (Multiplicative.ofAdd (c (w x) (v y)))) : G) = ⁅(x : G), y⁆) ∧
      (∀ x : R, ((e.symm (Multiplicative.ofAdd (s (w x)))) : G) = (x : G) ^ 2) ∧
      (c = 0 ↔ R ≤ center G) ∧
      (∀ x y z : G, c (b y z) (v x) + c (b z x) (v y) + c (b x y) (v z) = 0) ∧
      (∀ x y : G, c (q x) (v y) = c (b x y) (v x) + s (b x y)) := by
  dsimp only
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let W := ExponentTwoLayerQuotient R
  let v (y : G) : ExponentTwoLayerSpace (⊤ : Subgroup G) :=
    Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨y, mem_top y⟩)
  let w (x : R) : ExponentTwoLayerSpace R :=
    Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) x)
  let B := Multiplicative (ZMod 2)
  obtain ⟨e, c, hc⟩ := exists_thirdLayer_commutator_pairing hP3
  let b (x y : G) := w ⟨⁅x, y⁆, ambient_commutator_mem_second x y⟩
  let q (x : G) := w ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩
  let E : B →* G := K.subtype.comp e.symm.toMonoidHom
  let φ (a : ZMod 2) := E (Multiplicative.ofAdd a)
  have hinj : Function.Injective φ := Subtype.val_injective.comp
    (e.symm.injective.comp Multiplicative.ofAdd.injective)
  have hadd (a b : ZMod 2) : φ (a + b) = φ a * φ b := E.map_mul _ _
  have hzero : φ 0 = 1 := E.map_one
  have hcent : K ≤ center G := normal_card_two_le_center K hP3
  have hRK : ⁅R, ⊤⁆ ≤ K := le_sup_left
  have hsq (a : G) (ha : a ∈ K) : a ^ 2 = 1 := by
    let a' : K := ⟨a, ha⟩
    have h : a' ^ 2 = 1 := (congrArg (fun k : ℕ => a' ^ k) hP3.symm).trans pow_card_eq_one'
    exact congrArg Subtype.val h
  let f : R →* B := e.toMonoidHom.comp
    ((centralSquare hcent hsq hRK le_rfl).codRestrict K (fun x => square_mem_exponentTwoLayer x.property))
  have hf : K.subgroupOf R ≤ f.ker := by
    intro x hx
    change e ⟨(x : G) ^ 2, _⟩ = 1
    rw [← map_one e]
    exact congrArg e (Subtype.ext (hsq x hx))
  let m : W →* B := QuotientGroup.lift (K.subgroupOf R) f hf
  let a : ExponentTwoLayerSpace R →+ ZMod 2 :=
    { toFun := fun x => (m x.toMul).toAdd
      map_zero' := by
        change (m 1).toAdd = 0
        rw [map_one]
        rfl
      map_add' := by
        intro x y
        change (m (x.toMul * y.toMul)).toAdd = (m x.toMul).toAdd + (m y.toMul).toAdd
        rw [map_mul]
        rfl }
  let s := a.toZModLinearMap 2
  have hc' (x : R) (y : G) : φ (c (w x) (v y)) = ⁅(x : G), y⁆ := hc x y
  have hs (x : R) : φ (s (w x)) = (x : G) ^ 2 := by
    change ((e.symm (e ⟨(x : G) ^ 2, _⟩)) : G) = _
    rw [e.symm_apply_apply]
  refine ⟨e, c, s, hc, hs, ?_, ?_, ?_⟩
  · constructor
    · intro hz x hx
      apply mem_center_iff.mpr
      intro y
      have h : φ (c (w ⟨x, hx⟩) (v y)) = ⁅x, y⁆ := hc ⟨x, hx⟩ y
      rw [hz, LinearMap.zero_apply, LinearMap.zero_apply, hzero] at h
      exact (commutatorElement_eq_one_iff_mul_comm.mp h.symm).symm
    · intro hr
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (K.subgroupOf R) x.toMul
      obtain ⟨y, hy⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) y.toMul
      have hx' : w x = Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) x) := rfl
      simp only [hx, ofMul_toMul] at hx'
      have hy' : v y = Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) y) := rfl
      simp only [hy, ofMul_toMul] at hy'
      change c _ _ = 0
      rw [← hx', ← hy']
      apply hinj
      rw [hzero, hc']
      exact commutatorElement_eq_one_iff_mul_comm.mpr ((mem_center_iff.mp (hr x.property) y).symm)
  · intro x y z
    change c (b y z) (v x) + c (b z x) (v y) + c (b x y) (v z) = 0
    apply hinj
    rw [hadd, hadd, hzero]
    simp only [b, hc']
    exact thirdLayer_commutator_jacobi hP3 x y z
  · intro x y
    change c (q x) (v y) = c (b x y) (v x) + s (b x y)
    apply hinj
    rw [hadd]
    simp only [q, b, hc', hs]
    exact thirdLayer_square_commutator hP3 x y

end Erdos1160

/-- info: 'Erdos1160.exists_thirdLayer_scalar_relations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_thirdLayer_scalar_relations
