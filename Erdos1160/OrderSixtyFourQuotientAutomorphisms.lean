module

public import Erdos1160.OrderThirtyTwoRankData
public import Erdos1160.OrderSixtyFourAutomorphismData
public import Erdos1160.OrderSixtyFourCocycleData

import Mathlib.Tactic.FinCases

/-!
# Quotient automorphisms for the order-sixty-four count

The packed permutations respect right multiplication by the generators.
The certified words extend this to multiplication by every element.
-/

@[expose] public section

namespace Erdos1160

/-- The model of the quotient used by a generator-column certificate. -/
abbrev OrderSixtyFourQuotientModel (i : Fin 90) :=
  OrderThirtyTwoRankModel (order64CocycleChart i).parentIndex

/-- Decode one table label from a five-bit permutation entry. -/
def order64DecodePermutation (code : ℕ) (a : Fin 32) : Fin 32 := Fin.ofNat 32 (code >>> (5 * a.val))

/-- Multiplication in the table labels of an order-thirty-two model. -/
def order64QuotientTable (j : Fin 95) : Fin 32 → Fin 32 → Fin 32 :=
  orderThirtyTwoTableMul (orderThirtyTwoRankChart j).parent (orderThirtyTwoRankChart j).assignment

/-- Validate a permutation and its inverse on identity and generator products. -/
def order64AutCheck (j : Fin 95) (p : ℕ × ℕ) : Bool :=
  let f := order64DecodePermutation p.1
  let g := order64DecodePermutation p.2
  let C := orderThirtyTwoRankChart j
  f 0 == 0 && (List.finRange 32).all fun a =>
    (g (f a) == a) && (f (g a) == a) && (List.finRange C.rank).all fun k =>
      f (order64QuotientTable j a (C.generators k)) == order64QuotientTable j (f a) (f (C.generators k))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Every supplied quotient permutation satisfies the generator checks. -/
theorem order64AutCheck_all (i : Fin 90) :
    (order64AutRows i).all (order64AutCheck (order64CocycleChart i).parentIndex) = true := by
  fin_cases i <;> decide +kernel

/-- The model map induced by a permutation of its table labels. -/
def order64LabelMap (j : Fin 95) (code : ℕ) (x : OrderThirtyTwoRankModel j) : OrderThirtyTwoRankModel j :=
  let e := orderThirtyTwoRankEquiv j
  e.symm (order64DecodePermutation code (e x))

/-- A validated permutation induces an automorphism on the model. -/
def order64AutomorphismOfCheck (j : Fin 95) (p : ℕ × ℕ) (hp : order64AutCheck j p = true)
    (hw : ∀ a, ((orderThirtyTwoRankWords j a).map (orderThirtyTwoRankGenerators j)).prod = a) :
    MulAut (OrderThirtyTwoRankModel j) := by
  let e := orderThirtyTwoRankEquiv j
  let f := order64LabelMap j p.1
  let g := order64LabelMap j p.2
  have hgood : order64DecodePermutation p.1 0 = 0 ∧ ∀ a : Fin 32,
      order64DecodePermutation p.2 (order64DecodePermutation p.1 a) = a ∧ order64DecodePermutation p.1 (order64DecodePermutation p.2 a) = a ∧
      ∀ k : Fin (orderThirtyTwoRankChart j).rank,
        order64DecodePermutation p.1 (order64QuotientTable j a ((orderThirtyTwoRankChart j).generators k)) =
          order64QuotientTable j (order64DecodePermutation p.1 a) (order64DecodePermutation p.1 ((orderThirtyTwoRankChart j).generators k)) := by
    simp only [order64AutCheck, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      true_implies, beq_iff_eq] at hp
    exact ⟨hp.1, fun a => ⟨hp.2 a |>.1.1, hp.2 a |>.1.2, hp.2 a |>.2⟩⟩
  refine { toFun := f, invFun := g, left_inv := ?_, right_inv := ?_, map_mul' := ?_ }
  · intro a
    apply e.injective
    change e (e.symm (order64DecodePermutation p.2 (e (e.symm (order64DecodePermutation p.1 (e a)))))) = e a
    simp only [Equiv.apply_symm_apply]
    exact (hgood.2 (e a)).1
  · intro a
    apply e.injective
    change e (e.symm (order64DecodePermutation p.1 (e (e.symm (order64DecodePermutation p.2 (e a)))))) = e a
    simp only [Equiv.apply_symm_apply]
    exact (hgood.2 (e a)).2.1
  · refine map_mul_of_generator_words (orderThirtyTwoRankGenerators j) (orderThirtyTwoRankWords j) hw f ?_ ?_
    · apply e.injective
      change e (e.symm (order64DecodePermutation p.1 (e 1))) = e 1
      have he : e 1 = 0 := rfl
      rw [Equiv.apply_symm_apply, he]
      exact hgood.1
    · intro a k
      apply e.injective
      change e (e.symm (order64DecodePermutation p.1 (e (a * e.symm ((orderThirtyTwoRankChart j).generators k))))) =
        e (e.symm (order64DecodePermutation p.1 (e a)) * e.symm (order64DecodePermutation p.1 (e (e.symm ((orderThirtyTwoRankChart j).generators k)))))
      simp only [Equiv.apply_symm_apply]
      have he : order64QuotientTable j (e a) ((orderThirtyTwoRankChart j).generators k) =
          e (a * e.symm ((orderThirtyTwoRankChart j).generators k)) := by
        simp only [order64QuotientTable, orderThirtyTwoTableMul, e, orderThirtyTwoRankEquiv,
          Equiv.symm_apply_apply]
      rw [← he]
      exact (hgood.2 (e a)).2.2 k

/-- The checked automorphism from one packed generator in the orbit certificate. -/
def order64QuotientAut (i : Fin 90) (g : Fin (order64AutRows i).length)
    (hw : let j := (order64CocycleChart i).parentIndex
      ∀ a, ((orderThirtyTwoRankWords j a).map (orderThirtyTwoRankGenerators j)).prod = a) :
    MulAut (OrderSixtyFourQuotientModel i) :=
  order64AutomorphismOfCheck (order64CocycleChart i).parentIndex ((order64AutRows i).get g)
    (List.all_eq_true.mp (order64AutCheck_all i) _ (List.get_mem _ _)) hw

end Erdos1160
