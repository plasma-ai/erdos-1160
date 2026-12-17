module

public import Erdos1160.PrimeSylowElements
public import Erdos1160.PrimeOrderGeneratorCensus
import all Erdos1160.Order2464And3432Solvable

/-! # Parity of the prime-order elements centralizing an involution -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160

/-- Conjugation by an involution acts evenly on the elements of order p.
Its fixed points are the elements of order p in the involution centralizer. -/
theorem involution_centralizer_prime_order_mod_four {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] (hg : 2 < Nat.card G) (p : ℕ) (t : G) (ht : t ^ 2 = 1) :
    Nat.card {x : centralizer ({t} : Set G) // orderOf x = p} ≡
      Nat.card {x : G // orderOf x = p} [MOD 4] := by
  let X := {x : G // orderOf x = p}
  let D := centralizer ({t} : Set G)
  let : MulAction G X := {
    smul g x := ⟨MulAut.conj g x.val, ((MulAut.conj g).orderOf_eq _).trans x.property⟩
    one_smul x := Subtype.ext (by change (1 : G) * x.val * 1⁻¹ = x.val; simp)
    mul_smul a b x := Subtype.ext (by
      change (a*b) * x.val * (a*b)⁻¹ = a * (b * x.val * b⁻¹) * a⁻¹
      simp [mul_assoc]) }
  let e : fixedBy X t ≃ {x : D // orderOf x = p} := {
    toFun x := ⟨⟨x.val.val, mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp
      (congrArg Subtype.val (mem_fixedBy.mp x.property))).symm⟩,
      (Subgroup.orderOf_coe _).symm.trans x.val.property⟩
    invFun x := ⟨⟨x.val.val,(Subgroup.orderOf_coe _).trans x.property⟩,mem_fixedBy.mpr
      (Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (mem_centralizer_singleton_iff.mp x.val.property).symm))⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [← Nat.card_congr e]
  exact simple_involution_card_fixedBy_modEq_four (X := X) hg ht

end Erdos1160

/-- info: 'Erdos1160.involution_centralizer_prime_order_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.involution_centralizer_prime_order_mod_four
