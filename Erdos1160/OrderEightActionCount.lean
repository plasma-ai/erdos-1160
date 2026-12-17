module

public import Erdos1160.TernaryOrderEightCertificate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Counting homomorphisms from the groups of order eight

The five encoded groups have one, two, three, two, and two generators.
The second generator is an involution in the cyclic product and dihedral
models. All three generators are involutions in the elementary model.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

private local instance (i : Fin 5) : DecidableEq (OrderEightParent i) :=
  inferInstanceAs (DecidableEq (Fin 8))

private theorem order_eight_hom_ext {i : Fin 5} {A : Type*} [Group A]
    {f g : OrderEightParent i →* A}
    (h : ∀ j, f (orderEightGen i j) = g (orderEightGen i j)) : f = g := by
  apply MonoidHom.ext
  intro x
  rw [orderEight_gen_factorization i x]
  simp only [map_mul, map_pow, h]

private theorem card_cyclic_model_homs_le {A : Type*} [Group A] [Finite A] :
    Nat.card (OrderEightParent 0 →* A) ≤ Nat.card A := by
  refine Nat.card_le_card_of_injective (fun f : OrderEightParent 0 →* A => f (orderEightGen 0 0)) ?_
  intro f g h
  apply order_eight_hom_ext
  intro j
  fin_cases j
  · exact h
  · change f (orderEightGen 0 1) = g (orderEightGen 0 1)
    rw [show orderEightGen 0 1 = 1 by decide +kernel, map_one, map_one]
  · change f (orderEightGen 0 2) = g (orderEightGen 0 2)
    rw [show orderEightGen 0 2 = 1 by decide +kernel, map_one, map_one]

private theorem card_two_generator_model_homs_le {i : Fin 5} {A : Type*} [Group A] [Finite A]
    (hId : orderEightGen i 2 = 1) :
    Nat.card (OrderEightParent i →* A) ≤ Nat.card A ^ 2 := by
  rw [pow_two, ← Nat.card_prod]
  refine Nat.card_le_card_of_injective
    (fun f : OrderEightParent i →* A => (f (orderEightGen i 0), f (orderEightGen i 1))) ?_
  intro f g h
  apply order_eight_hom_ext
  intro j
  fin_cases j
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · change f (orderEightGen i 2) = g (orderEightGen i 2)
    rw [hId, map_one, map_one]

private theorem card_two_generator_model_invol_homs_le {i : Fin 5} {A : Type*}
    [Group A] [Finite A] (hId : orderEightGen i 2 = 1) (hInv : orderEightGen i 1 ^ 2 = 1) :
    Nat.card (OrderEightParent i →* A) ≤ Nat.card A * Nat.card {u : A // u ^ 2 = 1} := by
  rw [← Nat.card_prod]
  let encode (f : OrderEightParent i →* A) : A × {u : A // u ^ 2 = 1} :=
    (f (orderEightGen i 0), ⟨f (orderEightGen i 1), by rw [← map_pow, hInv, map_one]⟩)
  refine Nat.card_le_card_of_injective encode ?_
  intro f g h
  apply order_eight_hom_ext
  intro j
  fin_cases j
  · exact congrArg Prod.fst h
  · exact congrArg (fun p : A × {u : A // u ^ 2 = 1} => p.2.val) h
  · change f (orderEightGen i 2) = g (orderEightGen i 2)
    rw [hId, map_one, map_one]

private theorem card_elementary_model_homs_le {A : Type*} [Group A] [Finite A] :
    Nat.card (OrderEightParent 2 →* A) ≤ Nat.card {u : A // u ^ 2 = 1} ^ 3 := by
  let I := {u : A // u ^ 2 = 1}
  have hInv : ∀ j : Fin 3, orderEightGen 2 j ^ 2 = 1 := by decide +kernel
  let encode (f : OrderEightParent 2 →* A) (j : Fin 3) : I :=
    ⟨f (orderEightGen 2 j), by rw [← map_pow, hInv, map_one]⟩
  calc
    _ ≤ Nat.card (Fin 3 → I) := Nat.card_le_card_of_injective encode fun _ _ h =>
      order_eight_hom_ext fun j => congrArg (fun k : Fin 3 → I => (k j).val) h
    _ = _ := by rw [Nat.card_fun, Nat.card_fin]

/-- Bound the total number of homomorphisms from the five order-eight models
using the target order and the number of target elements whose square is one. -/
theorem card_order_eight_model_homs_sum_le {A : Type*} [Group A] [Finite A] {a b : ℕ}
    (ha : Nat.card A ≤ a) (hb : Nat.card {u : A // u ^ 2 = 1} ≤ b) :
    (∑ i : Fin 5, Nat.card (OrderEightParent i →* A)) ≤ a + 2 * a * b + a ^ 2 + b ^ 3 := by
  have h0 : Nat.card (OrderEightParent 0 →* A) ≤ a := card_cyclic_model_homs_le.trans ha
  have h1 : Nat.card (OrderEightParent 1 →* A) ≤ a * b :=
    (card_two_generator_model_invol_homs_le (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul ha hb)
  have h2 : Nat.card (OrderEightParent 2 →* A) ≤ b ^ 3 :=
    card_elementary_model_homs_le.trans (Nat.pow_le_pow_left hb 3)
  have h3 : Nat.card (OrderEightParent 3 →* A) ≤ a * b :=
    (card_two_generator_model_invol_homs_le (by decide +kernel) (by decide +kernel)).trans
      (Nat.mul_le_mul ha hb)
  have h4 : Nat.card (OrderEightParent 4 →* A) ≤ a ^ 2 :=
    (card_two_generator_model_homs_le (by decide +kernel)).trans (Nat.pow_le_pow_left ha 2)
  rw [show (∑ i : Fin 5, Nat.card (OrderEightParent i →* A)) =
    Nat.card (OrderEightParent 0 →* A) + Nat.card (OrderEightParent 1 →* A) +
      Nat.card (OrderEightParent 2 →* A) + Nat.card (OrderEightParent 3 →* A) +
      Nat.card (OrderEightParent 4 →* A) by simp [Fin.sum_univ_succ, Nat.add_assoc]]
  rw [Nat.mul_assoc, two_mul]
  omega

end Erdos1160

/-- info: 'Erdos1160.card_order_eight_model_homs_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order_eight_model_homs_sum_le
