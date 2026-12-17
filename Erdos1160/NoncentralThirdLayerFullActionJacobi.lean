module

public import Erdos1160.NoncentralThirdLayerFullAction

import Mathlib.Tactic.Group

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- The Jacobi product for a strict pair in the third-layer centralizer has
one correction, the commutator of the two head relators. -/
theorem full_thirdLayer_action_jacobi_with_commutator {G : Type*} [Group G]
    (hL : Nat.card (exponentTwoLayer (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)))) = 2)
    (x y z : G)
    (hy : ∀ u ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute y u)
    (hz : ∀ u ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute z u) :
    ⁅x, ⁅y, z⁆⁆ * ⁅y, ⁅z, x⁆⁆ * ⁅z, ⁅x, y⁆⁆ = ⁅⁅x, y⁆, ⁅x, z⁆⁆ := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hR (g h : G) : ⁅g, h⁆ ∈ R := mem_sup_left (commutator_mem_commutator (mem_top g) (mem_top h))
  have hK (g : G) (r : R) : ⁅g, (r : G)⁆ ∈ K := mixed_commutator_mem_exponentTwoLayer r g
  have hRK (r : R) (u : K) : Commute (r : G) (u : G) :=
    secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL r u
  let A := ⁅x, y⁆
  let B := ⁅x, z⁆
  let C := ⁅y, z⁆
  let X := ⁅x, C⁆
  let Y := ⁅z, A⁆
  let Z := ⁅y, ⁅z, x⁆⁆
  have hA : A ∈ R := hR x y
  have hB : B ∈ R := hR x z
  have hC : C ∈ R := hR y z
  have hY : Y ∈ K := hK z ⟨A, hA⟩
  have hZ : Z ∈ K := hK y ⟨⁅z, x⁆, hR z x⟩
  have hRC (r : R) : Commute (r : G) C :=
    (full_thirdLayer_action_upper_relators_centralize_secondLayer hL y z hy hz r).2
  have hCA : Commute C A := (hRC ⟨A, hA⟩).symm
  have hCB : Commute C B := (hRC ⟨B, hB⟩).symm
  have hCY : Commute C Y := hRK ⟨C, hC⟩ ⟨Y, hY⟩
  have hBY : Commute B Y := hRK ⟨B, hB⟩ ⟨Y, hY⟩
  have hZY : Commute Z Y := hRK ⟨Z, exponentTwoLayer_le R hZ⟩ ⟨Y, hY⟩
  have hZBA : Commute Z (B * A) :=
    (hRK ⟨B, hB⟩ ⟨Z, hZ⟩).symm.mul_right (hRK ⟨A, hA⟩ ⟨Z, hZ⟩).symm
  have hsplit (a b g : G) : ⁅a * b, g⁆ = ⁅a, ⁅b, g⁆⁆ * ⁅b, g⁆ * ⁅a, g⁆ := by
    rw [commutatorElement_mul_left_eq_conj_mul]
    change MulAut.conj a ⁅b, g⁆ * ⁅a, g⁆ = _
    rw [conj_eq_commutatorElement_mul]
  have hcyc := commutatorElement_mul_left_mul x y z
  rw [hsplit, hsplit, hsplit] at hcyc
  change (X * C * B) * (Y * A * ⁅z, y⁆) * (Z * ⁅z, x⁆ * ⁅y, x⁆) = 1 at hcyc
  rw [← commutatorElement_inv y z, ← commutatorElement_inv x z, ← commutatorElement_inv x y] at hcyc
  change (X * C * B) * (Y * A * C⁻¹) * (Z * B⁻¹ * A⁻¹) = 1 at hcyc
  have hmid : C * B * Y * A * C⁻¹ = Y * (B * A) := by
    calc
      _ = C * (B * (Y * A)) * C⁻¹ := by group
      _ = (B * (Y * A)) * C * C⁻¹ := by rw [(hCB.mul_right (hCY.mul_right hCA)).eq]
      _ = B * (Y * A) := by group
      _ = _ := by rw [← mul_assoc, hBY.eq, mul_assoc]
  have hcorr : (X * Z * Y) * ⁅B, A⁆ = 1 := by
    calc
      _ = X * ((Z * Y) * (B * A)) * (B⁻¹ * A⁻¹) := by rw [commutatorElement_def]; group
      _ = X * ((Y * Z) * (B * A)) * (B⁻¹ * A⁻¹) := by rw [hZY.eq]
      _ = X * Y * (B * A) * Z * (B⁻¹ * A⁻¹) := by rw [mul_assoc Y Z, hZBA.eq]; group
      _ = X * (Y * (B * A)) * Z * (B⁻¹ * A⁻¹) := by group
      _ = (X * C * B) * (Y * A * C⁻¹) * (Z * B⁻¹ * A⁻¹) := by rw [← hmid]; group
      _ = _ := hcyc
  exact (eq_inv_of_mul_eq_one_left hcorr).trans (commutatorElement_inv B A)

end Erdos1160

/-- info: 'Erdos1160.full_thirdLayer_action_jacobi_with_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.full_thirdLayer_action_jacobi_with_commutator
