module

public import Erdos1160.ExponentTwoGanea

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- A commutator between the second layer and the ambient group is unchanged
when its arguments are switched if the third layer has exponent at most two. -/
theorem thirdLayer_commutator_swap_of_exponent_two {G : Type*} [Group G]
    (hsq : ∀ a ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), a ^ 2 = 1)
    (a : exponentTwoLayer (⊤ : Subgroup G)) (g : G) : ⁅g, (a : G)⁆ = ⁅(a : G), g⁆ := by
  have hmem : ⁅(a : G), g⁆ ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) :=
    mem_sup_left (commutator_mem_commutator a.property (mem_top g))
  have hinv : ⁅(a : G), g⁆⁻¹ = ⁅(a : G), g⁆ :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hsq _ hmem)
  exact (commutatorElement_inv (a : G) g).symm.trans hinv

/-- The three cyclic nested commutators multiply to one when the third layer
is central of exponent at most two. -/
theorem thirdLayer_commutator_jacobi_of_central_exponent_two {G : Type*} [Group G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (hsq : ∀ a ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), a ^ 2 = 1)
    (x y z : G) : ⁅⁅y, z⁆, x⁆ * ⁅⁅z, x⁆, y⁆ * ⁅⁅x, y⁆, z⁆ = 1 := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  have hRK : ⁅R, ⊤⁆ ≤ K := le_sup_left
  let : CommGroup R :=
    { (inferInstance : Group R) with
      mul_comm := fun a b => Subtype.ext (commute_of_le_exponentTwoLayer hcent hsq hRK le_rfl a b).eq }
  let c (a b : G) : R := ⟨⁅a, b⁆, mem_sup_left (commutator_mem_commutator (mem_top a) (mem_top b))⟩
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
    Subtype.ext (thirdLayer_commutator_swap_of_exponent_two hsq (c b d) a).symm
  have hfinal : c (c y z : G) x * c (c z x : G) y * c (c x y : G) z = 1 := by
    rw [hswap x y z, hswap y z x, hswap z x y]
    change X * Z * Y = 1
    rw [mul_right_comm X Z Y]
    exact hcancel
  exact congrArg Subtype.val hfinal

end Erdos1160

/-- info: 'Erdos1160.thirdLayer_commutator_jacobi_of_central_exponent_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.thirdLayer_commutator_jacobi_of_central_exponent_two
