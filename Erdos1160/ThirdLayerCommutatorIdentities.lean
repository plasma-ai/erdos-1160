module

public import Erdos1160.ThirdLayerCommutatorPairing

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- Each ambient commutator belongs to the second exponent-two layer. -/
theorem ambient_commutator_mem_second {G : Type*} [Group G] (x y : G) :
    ⁅x, y⁆ ∈ exponentTwoLayer (⊤ : Subgroup G) :=
  mem_sup_left (commutator_mem_commutator (mem_top x) (mem_top y))

private theorem thirdLayer_nested_commutator_swap {G : Type*} [Group G]
    (hP3 : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2) (x y z : G) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅y, z⁆, x⁆ := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hK : ⁅⁅y, z⁆, x⁆ ∈ K := mem_sup_left
    (commutator_mem_commutator (ambient_commutator_mem_second y z) (mem_top x))
  let q : K := ⟨⁅⁅y, z⁆, x⁆, hK⟩
  have hsq : q ^ 2 = 1 := (congrArg (fun k : ℕ => q ^ k) hP3.symm).trans pow_card_eq_one'
  have hinv : q⁻¹ = q := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hsq)
  exact (commutatorElement_inv ⁅y, z⁆ x).symm.trans (congrArg Subtype.val hinv)

/-- The three cyclic nested commutators multiply to one when the third layer has order two. -/
theorem thirdLayer_commutator_jacobi {G : Type*} [Group G]
    (hP3 : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2) (x y z : G) :
    ⁅⁅y, z⁆, x⁆ * ⁅⁅z, x⁆, y⁆ * ⁅⁅x, y⁆, z⁆ = 1 := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hcent : K ≤ center G := normal_card_two_le_center K hP3
  have hRK : ⁅R, ⊤⁆ ≤ K := le_sup_left
  have hsq (a : G) (ha : a ∈ K) : a ^ 2 = 1 := by
    let a' : K := ⟨a, ha⟩
    have h : a' ^ 2 = 1 := (congrArg (fun k : ℕ => a' ^ k) hP3.symm).trans pow_card_eq_one'
    exact congrArg Subtype.val h
  let : CommGroup R :=
    { (inferInstance : Group R) with
      mul_comm := fun a b => Subtype.ext (commute_of_le_exponentTwoLayer hcent hsq hRK le_rfl a b).eq }
  let c (a b : G) : R := ⟨⁅a, b⁆, ambient_commutator_mem_second a b⟩
  have hsplit (a b d : G) : c (a * b) d = c a (c b d : G) * c b d * c a d := by
    apply Subtype.ext
    change ⁅a * b, d⁆ = ⁅a, ⁅b, d⁆⁆ * ⁅b, d⁆ * ⁅a, d⁆
    rw [commutatorElement_mul_left_eq_conj_mul]
    change MulAut.conj a ⁅b, d⁆ * ⁅a, d⁆ = _
    rw [conj_eq_commutatorElement_mul]
  have hinv (a b : G) : c a b = (c b a)⁻¹ := Subtype.ext (commutatorElement_inv b a).symm
  let X := c x (c y z : G)
  let Y := c z (c x y : G)
  let Z := c y (c z x : G)
  have hcyc : c (x * y) z * c (z * x) y * c (y * z) x = 1 :=
    Subtype.ext (commutatorElement_mul_left_mul x y z)
  have hcancel : X * Y * Z = 1 := by
    rw [hsplit, hsplit, hsplit] at hcyc
    change (X * c y z * c x z) * (Y * c x y * c z y) * (Z * c z x * c y x) = 1 at hcyc
    rw [hinv z y, hinv z x, hinv y x] at hcyc
    calc
      _ = (X * Y * Z) * ((c y z * (c y z)⁻¹) * (c x z * (c x z)⁻¹) * (c x y * (c x y)⁻¹)) := by simp
      _ = (X * c y z * c x z) * (Y * c x y * (c y z)⁻¹) * (Z * (c x z)⁻¹ * (c x y)⁻¹) := by ac_rfl
      _ = _ := hcyc
  have hswap (a b d : G) : c (c b d : G) a = c a (c b d : G) :=
    Subtype.ext (thirdLayer_nested_commutator_swap hP3 a b d).symm
  have hfinal : c (c y z : G) x * c (c z x : G) y * c (c x y : G) z = 1 := by
    rw [hswap x y z, hswap y z x, hswap z x y]
    change X * Z * Y = 1
    rw [mul_right_comm X Z Y]
    exact hcancel
  exact congrArg Subtype.val hfinal

/-- The commutator of a square is determined by the third layer and the square of the original commutator. -/
theorem thirdLayer_square_commutator {G : Type*} [Group G]
    (hP3 : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2) (x y : G) :
    ⁅x ^ 2, y⁆ = ⁅⁅x, y⁆, x⁆ * ⁅x, y⁆ ^ 2 := by
  rw [pow_two, commutatorElement_mul_left_eq_conj_mul]
  change MulAut.conj x ⁅x, y⁆ * ⁅x, y⁆ = _
  rw [conj_eq_commutatorElement_mul, thirdLayer_nested_commutator_swap hP3 x x y, mul_assoc, ← pow_two]

end Erdos1160

/-- info: 'Erdos1160.thirdLayer_commutator_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.thirdLayer_commutator_jacobi

/-- info: 'Erdos1160.thirdLayer_square_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.thirdLayer_square_commutator
