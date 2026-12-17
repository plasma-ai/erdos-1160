module

public import Erdos1160.ExponentTwoGanea

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- When the next exponent-two layer is central, a commutator with an
element of the subgroup has order dividing two. -/
theorem commutator_sq_eq_one_of_central_nextLayer {G : Type*} [Group G] {R : Subgroup G}
    (hcent : exponentTwoLayer R ≤ center G) (a : R) (g : G) : ⁅(a : G), g⁆ ^ 2 = 1 := by
  have hR : ⁅R, ⊤⁆ ≤ exponentTwoLayer R := le_sup_left
  let f := centralCommutatorLeft hcent hR g
  have hsq : ((a : G) ^ 2) ∈ center G := hcent (square_mem_exponentTwoLayer a.property)
  have h : f (a ^ 2) = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    ((mem_center_iff.mp hsq g).symm)
  exact (map_pow f a 2).symm.trans h

/-- A subgroup inside the second exponent-two layer is abelian when its
next layer is central. -/
theorem commute_of_central_nextLayer_of_le_exponentTwoLayer {G : Type*} [Group G] {R : Subgroup G}
    (hcent : exponentTwoLayer R ≤ center G) (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (a b : R) : Commute (a : G) (b : G) := by
  have hR : ⁅R, ⊤⁆ ≤ exponentTwoLayer R := le_sup_left
  let f := centralCommutatorRight hcent hR a
  have himage (g : G) : f g ∈ center G := hcent (hR (commutator_mem_commutator a.property (mem_top g)))
  have hker := exponentTwoLayer_top_le_ker f (fun g h => mem_center_iff.mp (himage h) (f g))
    (commutator_sq_eq_one_of_central_nextLayer hcent a)
  exact commutatorElement_eq_one_iff_commute.mp (hker (hPhi b.property))

/-- Centrality of the third exponent-two layer forces the second layer to be abelian. -/
theorem isMulCommutative_secondLayer_of_central_thirdLayer {G : Type*} [Group G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    IsMulCommutative (exponentTwoLayer (⊤ : Subgroup G)) :=
  isMulCommutative_iff.mpr fun a b => Subtype.ext
    (commute_of_central_nextLayer_of_le_exponentTwoLayer hcent le_rfl a b).eq

/-- Switching the arguments of a commutator with a second-layer element
preserves it if the third layer is central. -/
theorem thirdLayer_commutator_swap_of_central {G : Type*} [Group G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (a : exponentTwoLayer (⊤ : Subgroup G)) (g : G) : ⁅g, (a : G)⁆ = ⁅(a : G), g⁆ := by
  have h := commutator_sq_eq_one_of_central_nextLayer hcent a g
  have hinv : ⁅(a : G), g⁆⁻¹ = ⁅(a : G), g⁆ := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using h)
  exact (commutatorElement_inv (a : G) g).symm.trans hinv

private def ambientCommutatorInSecondLayer {G : Type*} [Group G] (x y : G) :
    exponentTwoLayer (⊤ : Subgroup G) :=
  ⟨⁅x, y⁆, mem_sup_left (commutator_mem_commutator (mem_top x) (mem_top y))⟩

/-- The square-commutator identity holds under centrality of the third layer. -/
theorem thirdLayer_square_commutator_of_central {G : Type*} [Group G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (x y : G) : ⁅x ^ 2, y⁆ = ⁅⁅x, y⁆, x⁆ * ⁅x, y⁆ ^ 2 := by
  have hswap : ⁅x, ⁅x, y⁆⁆ = ⁅⁅x, y⁆, x⁆ :=
    thirdLayer_commutator_swap_of_central hcent (ambientCommutatorInSecondLayer x y) x
  rw [pow_two, commutatorElement_mul_left_eq_conj_mul]
  change MulAut.conj x ⁅x, y⁆ * ⁅x, y⁆ = _
  rw [conj_eq_commutatorElement_mul, hswap, mul_assoc, ← pow_two]

/-- Ambient commutators have order dividing four if the third layer is central. -/
theorem ambient_commutator_pow_four_eq_one_of_central_thirdLayer {G : Type*} [Group G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (x y : G) : ⁅x, y⁆ ^ 4 = 1 := by
  let u := ambientCommutatorInSecondLayer x y
  let a : exponentTwoLayer (⊤ : Subgroup G) := ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩
  have hu : ⁅⁅x, y⁆, x⁆ ^ 2 = 1 := commutator_sq_eq_one_of_central_nextLayer hcent u x
  have ha : ⁅x ^ 2, y⁆ ^ 2 = 1 := commutator_sq_eq_one_of_central_nextLayer hcent a y
  have hmem : ⁅⁅x, y⁆, x⁆ ∈ exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) :=
    mem_sup_left (commutator_mem_commutator u.property (mem_top x))
  have hcomm : Commute ⁅⁅x, y⁆, x⁆ (⁅x, y⁆ ^ 2) :=
    (mem_center_iff.mp (hcent hmem) _).symm
  rw [thirdLayer_square_commutator_of_central hcent, hcomm.mul_pow, hu, one_mul, ← pow_mul] at ha
  exact ha

/-- Both squared nested commutators and the commutator of the input squares
are trivial under centrality of the third layer. -/
theorem thirdLayer_commutator_square_lifts_of_central {G : Type*} [Group G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (x y : G) :
    ⁅⁅x, y⁆, x⁆ ^ 2 = 1 ∧ ⁅⁅x, y⁆, y⁆ ^ 2 = 1 ∧
      ⁅x ^ 2, y ^ 2⁆ = (⁅⁅x, y⁆, x⁆ ^ 2)⁻¹ * ⁅x, y⁆ ^ 4 ∧
      ⁅x ^ 2, y ^ 2⁆ = (⁅⁅x, y⁆, y⁆ ^ 2)⁻¹ * ⁅x, y⁆ ^ 4 := by
  let u := ambientCommutatorInSecondLayer x y
  let a : exponentTwoLayer (⊤ : Subgroup G) := ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩
  let b : exponentTwoLayer (⊤ : Subgroup G) := ⟨y ^ 2, square_mem_exponentTwoLayer (mem_top y)⟩
  have ha : ⁅⁅x, y⁆, x⁆ ^ 2 = 1 := commutator_sq_eq_one_of_central_nextLayer hcent u x
  have hb : ⁅⁅x, y⁆, y⁆ ^ 2 = 1 := commutator_sq_eq_one_of_central_nextLayer hcent u y
  have hc : ⁅x ^ 2, y ^ 2⁆ = 1 := (commute_of_central_nextLayer_of_le_exponentTwoLayer hcent le_rfl a b).commutator_eq
  have hu := ambient_commutator_pow_four_eq_one_of_central_thirdLayer hcent x y
  exact ⟨ha, hb, by rw [hc, ha, hu, inv_one, one_mul], by rw [hc, hb, hu, inv_one, one_mul]⟩

/-- The three cyclic nested commutators multiply to one when the third layer
is central. -/
theorem thirdLayer_commutator_jacobi_of_central {G : Type*} [Group G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G)
    (x y z : G) : ⁅⁅y, z⁆, x⁆ * ⁅⁅z, x⁆, y⁆ * ⁅⁅x, y⁆, z⁆ = 1 := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let : CommGroup R :=
    { (inferInstance : Group R) with
      mul_comm := fun a b => Subtype.ext (commute_of_central_nextLayer_of_le_exponentTwoLayer hcent le_rfl a b).eq }
  let c (a b : G) : R := ambientCommutatorInSecondLayer a b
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
    Subtype.ext (thirdLayer_commutator_swap_of_central hcent (c b d) a).symm
  have hfinal : c (c y z : G) x * c (c z x : G) y * c (c x y : G) z = 1 := by
    rw [hswap x y z, hswap y z x, hswap z x y]
    change X * Z * Y = 1
    rw [mul_right_comm X Z Y]
    exact hcancel
  exact congrArg Subtype.val hfinal


end Erdos1160

/-- info: 'Erdos1160.isMulCommutative_secondLayer_of_central_thirdLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isMulCommutative_secondLayer_of_central_thirdLayer

/-- info: 'Erdos1160.thirdLayer_commutator_square_lifts_of_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.thirdLayer_commutator_square_lifts_of_central

/-- info: 'Erdos1160.thirdLayer_commutator_jacobi_of_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.thirdLayer_commutator_jacobi_of_central
