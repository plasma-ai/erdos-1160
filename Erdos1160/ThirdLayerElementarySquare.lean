module

public import Erdos1160.ThirdLayerElementaryJacobi

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- When the third layer has exponent at most two, a commutator with a square
is the nested commutator times the square of the original commutator. -/
theorem thirdLayer_square_commutator_of_exponent_two {G : Type*} [Group G]
    (hsq : ∀ a ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)), a ^ 2 = 1)
    (x y : G) : ⁅x ^ 2, y⁆ = ⁅⁅x, y⁆, x⁆ * ⁅x, y⁆ ^ 2 := by
  let a : exponentTwoLayer (⊤ : Subgroup G) :=
    ⟨⁅x, y⁆, mem_sup_left (commutator_mem_commutator (mem_top x) (mem_top y))⟩
  have hswap : ⁅x, ⁅x, y⁆⁆ = ⁅⁅x, y⁆, x⁆ := thirdLayer_commutator_swap_of_exponent_two hsq a x
  rw [pow_two, commutatorElement_mul_left_eq_conj_mul]
  change MulAut.conj x ⁅x, y⁆ * ⁅x, y⁆ = _
  rw [conj_eq_commutatorElement_mul, hswap, mul_assoc, ← pow_two]

end Erdos1160

/-- info: 'Erdos1160.thirdLayer_square_commutator_of_exponent_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.thirdLayer_square_commutator_of_exponent_two
