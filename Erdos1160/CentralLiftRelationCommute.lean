module

public import Erdos1160.ExponentTwoGanea

/-!
# Central lifts remove a relative commutator coordinate

When an ambient generator is central in the quotient by the new
relation kernel, its commutator map kills squares and commutators in
the elementary cover.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- An element of the square and commutator subgroup commutes in the
elementary cover with any lift of an element central modulo `N`. -/
theorem commutator_mem_exponentTwoLayer_of_central_mod {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] (z x : G)
    (hz : z ∈ exponentTwoLayer (⊤ : Subgroup G)) (hx : ∀ y, ⁅x, y⁆ ∈ N) :
    ⁅z, x⁆ ∈ exponentTwoLayer N := by
  let q := QuotientGroup.mk' (exponentTwoLayer N)
  let C := N.map q
  have hC : C ≤ center (G ⧸ exponentTwoLayer N) := exponentTwoLayer_quotient_central N
  have hmem (y : G) : q ⁅x, y⁆ ∈ C := mem_map_of_mem q (hx y)
  let f : G →* (G ⧸ exponentTwoLayer N) :=
    { toFun := fun y => q ⁅x, y⁆
      map_one' := by rw [commutatorElement_one_right, map_one]
      map_mul' := fun a b => by
        rw [commutatorElement_mul_right_eq_mul_conj, map_mul, map_mul, map_mul, map_inv]
        have hcomm := mem_center_iff.mp (hC (hmem b)) (q a)
        calc
          _ = q ⁅x, a⁆ * (q a * q ⁅x, b⁆ * (q a)⁻¹) := by simp only [mul_assoc]
          _ = _ := by rw [hcomm, mul_inv_cancel_right] }
  have hf : exponentTwoLayer (⊤ : Subgroup G) ≤ f.ker :=
    exponentTwoLayer_top_le_ker f
      (fun a b => mem_center_iff.mp (hC (hmem b)) (f a))
      (fun a => exponentTwoLayer_quotient_square N (hmem a))
  have hmap : q ⁅x, z⁆ = 1 := hf hz
  rw [map_commutatorElement] at hmap
  have h : ⁅z, x⁆ ∈ q.ker :=
    MonoidHom.mem_ker.mpr (by rw [map_commutatorElement, (commutatorElement_eq_one_iff_commute.mp hmap).symm.commutator_eq])
  rwa [QuotientGroup.ker_mk'] at h

end Erdos1160

/-- info: 'Erdos1160.commutator_mem_exponentTwoLayer_of_central_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.commutator_mem_exponentTwoLayer_of_central_mod
