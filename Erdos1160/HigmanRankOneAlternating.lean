module

public import Erdos1160.ExponentTwoGanea
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

variable {G : Type*} [Group G]

/-- A scalar on the central commutator subgroup yields an alternating form
on any binary quotient with central kernel. -/
theorem exists_scalarAlternatingForm_of_central_quotient
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (π : G →* Multiplicative V) (hπ : Function.Surjective π) (hπker : π.ker ≤ center G)
    (A : Subgroup G) (hA : A ≤ center G)
    (hc : ∀ x y : G, ⁅x, y⁆ ∈ A) (τ : A →* Multiplicative (ZMod 2)) :
    ∃ B : LinearMap.BilinForm (ZMod 2) V, LinearMap.BilinForm.IsAlt B ∧
      ∀ x y : G, B (π x).toAdd (π y).toAdd = (τ ⟨⁅x, y⁆, hc x y⟩).toAdd := by
  let U := Multiplicative (ZMod 2)
  have hAtop : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ A := commutator_le.mpr fun x _ y _ => hc x y
  let b (x : G) : G →* U := τ.comp <|
    (centralCommutatorRight hA hAtop ⟨x, mem_top _⟩).codRestrict A (hc x)
  have hb (x y : G) : b x y = τ ⟨⁅x, y⁆, hc x y⟩ := rfl
  have hb₁ (y : G) : b 1 y = 1 := by
    rw [hb, show (⟨⁅(1 : G), y⁆, hc 1 y⟩ : A) = 1 from Subtype.ext (commutatorElement_one_left y),
      map_one]
  have hbmul (x y z : G) : b (x * y) z = b x z * b y z := by
    rw [hb, hb, hb, ← map_mul]
    apply congrArg τ
    apply Subtype.ext
    exact (centralCommutatorLeft hA hAtop z).map_mul ⟨x, mem_top _⟩ ⟨y, mem_top _⟩
  have hkillR (x : G) : π.ker ≤ (b x).ker := by
    intro y hy
    change b x y = 1
    rw [hb, show (⟨⁅x, y⁆, hc x y⟩ : A) = 1 from Subtype.ext
      (commutatorElement_eq_one_iff_mul_comm.mpr (mem_center_iff.mp (hπker hy) x)), map_one]
  have hkillL (x y : G) (hx : x ∈ π.ker) : b x y = 1 := by
    rw [hb, show (⟨⁅x, y⁆, hc x y⟩ : A) = 1 from Subtype.ext
      (commutatorElement_eq_one_iff_mul_comm.mpr ((mem_center_iff.mp (hπker hx) y).symm)), map_one]
  let e : (G ⧸ π.ker) ≃* Multiplicative V := QuotientGroup.liftEquiv π.ker hπ rfl
  let r (x : G) : Multiplicative V →* U :=
    (QuotientGroup.lift π.ker (b x) (hkillR x)).comp e.symm.toMonoidHom
  have hr (x y : G) : r x (π y) = b x y := by
    change QuotientGroup.lift π.ker (b x) (hkillR x) (e.symm (π y)) = _
    have he : e (QuotientGroup.mk' π.ker y) = π y := rfl
    rw [← he, e.symm_apply_apply]
    rfl
  let f : G →* (Multiplicative V →* U) :=
    { toFun := r
      map_one' := by
        apply MonoidHom.ext
        intro y
        obtain ⟨y, rfl⟩ := hπ y
        exact (hr 1 y).trans (hb₁ y)
      map_mul' := by
        intro x y
        apply MonoidHom.ext
        intro z
        obtain ⟨z, rfl⟩ := hπ z
        change r (x * y) (π z) = r x (π z) * r y (π z)
        rw [hr, hr, hr, hbmul] }
  have hf : π.ker ≤ f.ker := by
    intro x hx
    change f x = 1
    apply MonoidHom.ext
    intro y
    obtain ⟨y, rfl⟩ := hπ y
    exact (hr x y).trans (hkillL x y hx)
  let m : Multiplicative V →* (Multiplicative V →* U) :=
    (QuotientGroup.lift π.ker f hf).comp e.symm.toMonoidHom
  have hm (x y : G) : m (π x) (π y) = b x y := by
    change QuotientGroup.lift π.ker f hf (e.symm (π x)) (π y) = _
    have he : e (QuotientGroup.mk' π.ker x) = π x := rfl
    rw [← he, e.symm_apply_apply]
    exact hr x y
  let a : V →+ (V →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun x => (show V →+ ZMod 2 from (m (Multiplicative.ofAdd x)).toAdditive).toZModLinearMap 2
      map_zero' := by
        apply LinearMap.ext
        intro v
        change (m 1 (Multiplicative.ofAdd v)).toAdd = 0
        rw [map_one]
        rfl
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro v
        change (m (Multiplicative.ofAdd x * Multiplicative.ofAdd y)
            (Multiplicative.ofAdd v)).toAdd = _
        rw [map_mul]
        rfl }
  let B := a.toZModLinearMap 2
  have hB (x y : G) : B (π x).toAdd (π y).toAdd = (τ ⟨⁅x, y⁆, hc x y⟩).toAdd :=
    congrArg Multiplicative.toAdd (hm x y)
  refine ⟨B, ?_, hB⟩
  intro v
  obtain ⟨x, hx⟩ := hπ (Multiplicative.ofAdd v)
  have hv : v = (π x).toAdd := congrArg Multiplicative.toAdd hx.symm
  rw [hv, hB]
  rw [show (⟨⁅x, x⁆, hc x x⟩ : A) = 1 from Subtype.ext (commutatorElement_self x), map_one]
  rfl

/-- A commutator has square one when the ambient commutators and the first
element's square are central. -/
theorem commutator_square_eq_one_of_central_square
    (A : Subgroup G) (hA : A ≤ center G) (hc : ∀ x y : G, ⁅x, y⁆ ∈ A)
    (x y : G) (hx : x ^ 2 ∈ center G) : ⁅x, y⁆ ^ 2 = 1 := by
  have hAtop : ⁅(⊤ : Subgroup G), ⊤⁆ ≤ A := commutator_le.mpr fun x _ y _ => hc x y
  let f := centralCommutatorLeft hA hAtop y
  have h := (f.map_pow (⟨x, mem_top _⟩ : (⊤ : Subgroup G)) 2).symm
  change ⁅x, y⁆ ^ 2 = ⁅x ^ 2, y⁆ at h
  exact h.trans (commutatorElement_eq_one_iff_mul_comm.mpr ((mem_center_iff.mp hx y).symm))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_scalarAlternatingForm_of_central_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_scalarAlternatingForm_of_central_quotient
