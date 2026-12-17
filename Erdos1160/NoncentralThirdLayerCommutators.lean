module

public import Erdos1160.ExponentTwoGanea
import Mathlib.Tactic.Group

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- A reversed mixed commutator lies in the next exponent-two layer. -/
theorem mixed_commutator_mem_exponentTwoLayer {R : Subgroup G} (r : R) (g : G) :
    ⁅g, (r : G)⁆ ∈ exponentTwoLayer R := by
  rw [← commutatorElement_inv]
  exact (exponentTwoLayer R).inv_mem (mem_sup_left (commutator_mem_commutator r.property (mem_top g)))

/-- A mixed commutator with an element that acts trivially on the third layer has
order dividing two when the second layer centralizes the third layer. -/
theorem mixed_commutator_sq_eq_one_of_centralizes_nextLayer {R : Subgroup G} (r : R) (h : G)
    (hr : ∀ z ∈ exponentTwoLayer R, Commute (r : G) z)
    (hh : ∀ z ∈ exponentTwoLayer R, Commute h z) : ⁅h, (r : G)⁆ ^ 2 = 1 := by
  rw [(hr _ (mixed_commutator_mem_exponentTwoLayer r h)).commutatorElement_pow_right]
  exact (hh _ (square_mem_exponentTwoLayer r.property)).commutator_eq

/-- The square of a second-layer element is central whenever its commutators
have order dividing two and commute with it. -/
theorem secondLayer_square_mem_center_of_elementary_nextLayer {R : Subgroup G} (r : R)
    (hr : ∀ z ∈ exponentTwoLayer R, Commute (r : G) z)
    (h₂ : ∀ z ∈ exponentTwoLayer R, z ^ 2 = 1) : (r : G) ^ 2 ∈ center G := by
  apply mem_center_iff.mpr
  intro g
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← (hr _ (mixed_commutator_mem_exponentTwoLayer r g)).commutatorElement_pow_right]
  exact h₂ _ (mixed_commutator_mem_exponentTwoLayer r g)

/-- A mixed square commutator is a nested commutator when the
original commutator has order dividing two. -/
theorem mixed_square_commutator_eq_nested_of_sq_eq_one (x r : G) (h₂ : ⁅x, r⁆ ^ 2 = 1) :
    ⁅x ^ 2, r⁆ = ⁅x, ⁅x, r⁆⁆ := by
  rw [pow_two, commutatorElement_mul_left_eq_conj_mul, commutatorElement_def x ⁅x, r⁆]
  congr 1
  exact (inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using h₂)).symm

/-- A commutator with an element acting trivially on the possible commutator
values satisfies the crossed commutator identity. -/
theorem nested_commutator_eq_of_centralizes_values {K : Subgroup G} [K.Normal]
    (habel : ∀ z ∈ K, ∀ w ∈ K, Commute z w) (x h r : G)
    (hmem : ∀ g : G, ⁅g, r⁆ ∈ K) (hh : ∀ z ∈ K, Commute h z) :
    ⁅⁅x, h⁆, r⁆ = ⁅x, ⁅h, r⁆⁆ := by
  have hconj (z : G) (hz : z ∈ K) : x⁻¹ * z * x ∈ K := by
    simpa using Subgroup.Normal.conj_mem inferInstance z hz x⁻¹
  have hcancel (a z : G) (hcz : Commute h (a⁻¹ * z * a)) :
      (a * h * a⁻¹) * z * (a * h * a⁻¹)⁻¹ = z := by
    calc
      _ = a * (h * (a⁻¹ * z * a)) * h⁻¹ * a⁻¹ := by group
      _ = a * ((a⁻¹ * z * a) * h) * h⁻¹ * a⁻¹ := by rw [hcz.eq]
      _ = z := by group
  have h₁ := hcancel x ⁅h, r⁆⁻¹ (hh _ (hconj _ (K.inv_mem (hmem h))))
  have h₂ := hh ⁅x⁻¹, r⁆ (hmem x⁻¹)
  have h₃ : x * ⁅x⁻¹, r⁆ * x⁻¹ = ⁅x, r⁆⁻¹ := by rw [commutatorElement_inv_left]; group
  have h₄ : ⁅h⁻¹, r⁆ = ⁅h, r⁆⁻¹ := by
    rw [commutatorElement_inv_left, ← commutatorElement_inv]
    rw [(hh _ (K.inv_mem (hmem h))).inv_left.eq, inv_mul_cancel_right]
  have h₅ : ⁅x * h * x⁻¹, r⁆ = x * ⁅h, r⁆ * x⁻¹ := by
    rw [commutatorElement_mul_left_eq_conj_mul (x * h),
      commutatorElement_mul_left_eq_conj_mul x h, mul_inv_rev]
    calc
      _ = (x * (h * ⁅x⁻¹, r⁆) * h⁻¹ * x⁻¹) * (x * ⁅h, r⁆ * x⁻¹ * ⁅x, r⁆) := by group
      _ = (x * ⁅x⁻¹, r⁆ * x⁻¹) * (x * ⁅h, r⁆ * x⁻¹) * ⁅x, r⁆ := by rw [h₂.eq]; group
      _ = x * ⁅h, r⁆ * x⁻¹ := by
        rw [h₃]
        have hc := habel ⁅x, r⁆⁻¹ (K.inv_mem (hmem x)) (x * ⁅h, r⁆ * x⁻¹)
          (Subgroup.Normal.conj_mem inferInstance _ (hmem h) x)
        rw [hc.eq, mul_assoc, inv_mul_cancel, mul_one]
  rw [commutatorElement_def x h, commutatorElement_mul_left_eq_conj_mul, h₄, h₁, h₅]
  have hc := habel ⁅h, r⁆⁻¹ (K.inv_mem (hmem h)) (x * ⁅h, r⁆ * x⁻¹)
    (Subgroup.Normal.conj_mem inferInstance _ (hmem h) x)
  rw [hc.eq, commutatorElement_def x ⁅h, r⁆]

/-- Restriction to a subgroup centralizing the values turns the mixed
commutator into an ordinary homomorphism. -/
def mixedCommutatorOfCentralizesNextLayer {R H : Subgroup G} (r : R)
    (hH : ∀ h : H, ∀ z ∈ exponentTwoLayer R, Commute (h : G) z) : H →* G where
  toFun h := ⁅(r : G), (h : G)⁆
  map_one' := commutatorElement_one_right _
  map_mul' a b := by
    change ⁅(r : G), (a : G) * (b : G)⁆ = ⁅(r : G), (a : G)⁆ * ⁅(r : G), (b : G)⁆
    have hc := hH a _ (mem_sup_left (commutator_mem_commutator r.property (mem_top (b : G))))
    rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅(r : G), (a : G)⁆ (a : G), hc.eq]
    simp [mul_assoc]

/-- Squares of elements centralizing the next layer commute with the lower
subgroup when that subgroup also centralizes the next layer. -/
theorem lower_commute_square_of_centralizes_nextLayer {R : Subgroup G} (r : R) (h : G)
    (hr : ∀ z ∈ exponentTwoLayer R, Commute (r : G) z)
    (hh : ∀ z ∈ exponentTwoLayer R, Commute h z) : Commute (r : G) (h ^ 2) := by
  have hmem : ⁅(r : G), h⁆ ∈ exponentTwoLayer R :=
    mem_sup_left (commutator_mem_commutator r.property (mem_top h))
  apply commutatorElement_eq_one_iff_commute.mp
  rw [← (hh _ hmem).commutatorElement_pow_right, ← commutatorElement_inv, inv_pow,
    mixed_commutator_sq_eq_one_of_centralizes_nextLayer r h hr hh, inv_one]

/-- Commutators of two elements centralizing the next layer also commute with
the lower subgroup if the next layer is abelian. -/
theorem lower_commute_commutator_of_centralizes_nextLayer {R H : Subgroup G} (r : R) (x y : H)
    (hH : ∀ h : H, ∀ z ∈ exponentTwoLayer R, Commute (h : G) z)
    (habel : ∀ z ∈ exponentTwoLayer R, ∀ w ∈ exponentTwoLayer R, Commute z w) :
    Commute (r : G) ⁅(x : G), (y : G)⁆ := by
  let f := mixedCommutatorOfCentralizesNextLayer r hH
  have hf (h : H) : f h ∈ exponentTwoLayer R := by
    change ⁅(r : G), (h : G)⁆ ∈ exponentTwoLayer R
    exact mem_sup_left (commutator_mem_commutator r.property (mem_top (h : G)))
  have h := (map_commutatorElement f (g₁ := x) (g₂ := y)).trans
    ((habel _ (hf x) _ (hf y)).commutator_eq)
  apply commutatorElement_eq_one_iff_commute.mp
  exact h

/-- Jacobi holds for three elements centralizing the third layer. -/
theorem thirdLayer_commutator_jacobi_of_centralizes {H : Subgroup G} (x y z : H)
    (hH : ∀ h : H, ∀ w ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute (h : G) w)
    (habel : ∀ a ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)),
      ∀ b ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), Commute a b) :
    ⁅⁅(x : G), (y : G)⁆, (z : G)⁆ * ⁅⁅(y : G), (z : G)⁆, (x : G)⁆ *
      ⁅⁅(z : G), (x : G)⁆, (y : G)⁆ = 1 := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  have hconj (r : R) (a b : H) : ⁅(r : G), (a : G) * (b : G) * (a : G)⁻¹⁆ = ⁅(r : G), (b : G)⁆ := by
    let f := mixedCommutatorOfCentralizesNextLayer r hH
    have hf (h : H) : f h ∈ exponentTwoLayer R := by
      change ⁅(r : G), (h : G)⁆ ∈ exponentTwoLayer R
      exact mem_sup_left (commutator_mem_commutator r.property (mem_top (h : G)))
    change f (a * b * a⁻¹) = f b
    rw [map_mul, map_mul, map_inv]
    have hc : Commute (f a) (f b) := habel _ (hf a) _ (hf b)
    rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  let r (a b : H) : R :=
    ⟨⁅(a : G), (b : G)⁆, mem_sup_left (commutator_mem_commutator (mem_top _) (mem_top _))⟩
  have h := commutatorElement_commutatorElement_conj_mul (x : G) (y : G) (z : G)
  change ⁅(r x y : G), (y : G) * (z : G) * (y : G)⁻¹⁆ *
    ⁅(r y z : G), (z : G) * (x : G) * (z : G)⁻¹⁆ *
    ⁅(r z x : G), (x : G) * (y : G) * (x : G)⁻¹⁆ = 1 at h
  rw [hconj (r x y) y z, hconj (r y z) z x, hconj (r z x) x y] at h
  exact h

end Erdos1160

/-- info: 'Erdos1160.secondLayer_square_mem_center_of_elementary_nextLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.secondLayer_square_mem_center_of_elementary_nextLayer

/-- info: 'Erdos1160.mixed_square_commutator_eq_nested_of_sq_eq_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_square_commutator_eq_nested_of_sq_eq_one

/-- info: 'Erdos1160.nested_commutator_eq_of_centralizes_values' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nested_commutator_eq_of_centralizes_values

/-- info: 'Erdos1160.lower_commute_square_of_centralizes_nextLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.lower_commute_square_of_centralizes_nextLayer

/-- info: 'Erdos1160.lower_commute_commutator_of_centralizes_nextLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.lower_commute_commutator_of_centralizes_nextLayer

/-- info: 'Erdos1160.thirdLayer_commutator_jacobi_of_centralizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.thirdLayer_commutator_jacobi_of_centralizes
