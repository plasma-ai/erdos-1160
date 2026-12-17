module

public import Erdos1160.OddAbelianInvolution
public import Erdos1160.OrderTwentySevenFactorPairs
public import Erdos1160.OrderTwoActions

/-!
# Abelian kernels in groups of order 54

The involution on the order-27 kernel fixes one factor and inverts the other.
The ten ordered pairs of abelian factors therefore give ten semidirect product models.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

local notation "Two" => Multiplicative (ZMod 2)

private def invertSecond (P N : Type*) [Group P] [CommGroup N] : MulAut (P × N) where
  toFun x := (x.1, x.2⁻¹)
  invFun x := (x.1, x.2⁻¹)
  left_inv x := Prod.ext rfl (inv_inv x.2)
  right_inv x := Prod.ext rfl (inv_inv x.2)
  map_mul' x y := Prod.ext rfl ((mul_inv_rev x.2 y.2).trans (mul_comm _ _))

private theorem invertSecond_involutive (P N : Type*) [Group P] [CommGroup N] :
    Function.Involutive (invertSecond P N) :=
  fun x => Prod.ext rfl (inv_inv x.2)

private def invertSecondAction (P N : Type*) [Group P] [CommGroup N] :
    Two →* MulAut (P × N) :=
  orderTwoActionOfInvolutive (invertSecond P N) (invertSecond_involutive P N)

/-- The semidirect product for each ordered pair of abelian factors of the kernel. -/
@[no_expose] noncomputable def orderFiftyFourAbelianKernelModel (i : Fin 10) : FiniteGrp.{0} :=
  let P := (orderTwentySevenAbelianFactorPair i).val.1
  let N := (orderTwentySevenAbelianFactorPair i).val.2
  let : CommGroup N :=
    { (inferInstance : Group N) with mul_comm := (orderTwentySevenAbelianFactorPair i).property.2 }
  let : Finite ((P × N) ⋊[invertSecondAction P N] Two) :=
    Finite.of_equiv ((P × N) × Two) SemidirectProduct.equivProd.symm
  FiniteGrp.of ((P × N) ⋊[invertSecondAction P N] Two)

/-- Every action of a group of order two on an abelian group of order 27 gives one of ten
semidirect product models. -/
theorem exists_mulEquiv_orderFiftyFourAbelianKernelModel (A : FiniteGrp.{0})
    (hA : Nat.card A = 27) (hab : IsAbelian A) (φ : Two →* MulAut A) :
    ∃ i : Fin 10, Nonempty (A ⋊[φ] Two ≃* orderFiftyFourAbelianKernelModel i) := by
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := hab }
  let α := φ orderTwoGenerator
  have hodd : Odd (Nat.card A) := by rw [hA]; decide
  obtain ⟨e, he⟩ := exists_mulEquiv_fixed_inverted hodd α (orderTwoAction_involutive φ)
  let P := involutionFixedSubgroup α
  let N := involutionInvertedSubgroup α
  have hcard : Nat.card P * Nat.card N = 27 := by
    rw [← Nat.card_prod, Nat.card_congr e.toEquiv, hA]
  obtain ⟨i, ⟨eP⟩, ⟨eN⟩⟩ := exists_orderTwentySevenAbelianFactorPair
    (FiniteGrp.of P) (FiniteGrp.of N) (fun a b => @mul_comm P _ a b) (fun a b => @mul_comm N _ a b)
    hcard
  let Q := (orderTwentySevenAbelianFactorPair i).val.1
  let M := (orderTwentySevenAbelianFactorPair i).val.2
  let : CommGroup M :=
    { (inferInstance : Group M) with mul_comm := (orderTwentySevenAbelianFactorPair i).property.2 }
  let f : P × N ≃* Q × M := eP.prodCongr eN
  let e' : Q × M ≃* A := f.symm.trans e
  refine ⟨i, ⟨(orderTwoSemidirectCongr (invertSecondAction Q M) φ e' ?_).symm⟩⟩
  intro z
  have hinv : invertSecondAction Q M orderTwoGenerator = invertSecond Q M :=
    orderTwoActionOfInvolutive_generator _ _
  rw [hinv]
  obtain ⟨x, rfl⟩ := f.surjective z
  have hf : invertSecond Q M (f x) = f (x.1, x.2⁻¹) :=
    Prod.ext rfl (map_inv eN x.2).symm
  rw [hf]
  change e (f.symm (f (x.1, x.2⁻¹))) = α (e (f.symm (f x)))
  simp only [MulEquiv.symm_apply_apply, he]
  change (x.1 : A) * (x.2 : A)⁻¹ = α ((x.1 : A) * (x.2 : A))
  rw [map_mul, show α (x.1 : A) = (x.1 : A) from x.1.property,
    show α (x.2 : A) = (x.2 : A)⁻¹ from x.2.property]

end Erdos1160

/--
info: 'Erdos1160.exists_mulEquiv_orderFiftyFourAbelianKernelModel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_mulEquiv_orderFiftyFourAbelianKernelModel
