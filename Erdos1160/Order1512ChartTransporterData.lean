module

public import Erdos1160.Order1512ChartPairData
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The order-three subgroups used to count chart transporters
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- The block carrying the second marked point in each chart. -/
def order1512ChartMarkedBlock (c : Fin 3) : Fin 5 :=
  if c = 0 then 2 else if c = 1 then 0 else 4

theorem order1512ChartMarkedBlock_length (c : Fin 3) :
    order1512ChartBlockLength c (order1512ChartMarkedBlock c) =
      if c = 1 then 2 else 1 := by
  have h : ∀ i : Fin 3, order1512ChartBlockLength i (order1512ChartMarkedBlock i) =
      if i = 1 then 2 else 1 := by decide +kernel
  exact h c

/-- The square of the linear generator is the distinguished order-three element. -/
def order1512ChartThree (c : Fin 3) : Perm Order1512Points :=
  order1512ChartLinearGenerator c ^ 2

theorem order1512ChartThree_order (c : Fin 3) : orderOf (order1512ChartThree c) = 3 := by
  have hd : 2 ∣ orderOf (order1512ChartLinearGenerator c) := by
    rw [order1512ChartLinearGenerator_order]
    decide
  rw [order1512ChartThree, orderOf_pow_of_dvd (by decide : (2 : ℕ) ≠ 0) hd,
    order1512ChartLinearGenerator_order]

theorem order1512ChartThree_none (c : Fin 3) : order1512ChartThree c none = none := by
  rw [order1512ChartThree, order1512ChartLinearGenerator, ← map_pow, order1512BlockLinearHom_none]

theorem order1512ChartThree_marked (c : Fin 3) :
    order1512ChartThree c (some (order1512ChartMarkedBlock c, 0)) =
      some (order1512ChartMarkedBlock c, 0) := by
  have h : ∀ i : Fin 3, order1512ChartThree i (some (order1512ChartMarkedBlock i, 0)) =
      some (order1512ChartMarkedBlock i, 0) := by decide +kernel
  exact h c

/-- The fixed-point count of the distinguished order-three element. -/
def order1512ChartFixedCount (c : Fin 3) : ℕ :=
  if c = 1 then 3 else 6

/-- The number of nontrivial cycles of the distinguished order-three element. -/
def order1512ChartCycleCount (c : Fin 3) : ℕ :=
  if c = 1 then 11 else 10

theorem order1512ChartThree_fixedPoints (c : Fin 3) :
    Nat.card (Function.fixedPoints (order1512ChartThree c)) = order1512ChartFixedCount c := by
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {p : Order1512Points // order1512ChartThree c p = p} = _
  rw [Fintype.card_subtype]
  have h : ∀ i : Fin 3,
      (Finset.univ.filter fun p : Order1512Points => order1512ChartThree i p = p).card =
        order1512ChartFixedCount i := by decide +kernel
  exact h c

theorem order1512ChartThree_cycleType (c : Fin 3) :
    (order1512ChartThree c).cycleType = Multiset.replicate (order1512ChartCycleCount c) 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : order1512ChartThree c ^ 3 = 1 := by
    rw [← order1512ChartThree_order c, pow_orderOf_eq_one]
  have hrep := Perm.cycleType_of_pow_prime_eq_one hp
  have hsum : (order1512ChartThree c).cycleType.sum =
      (order1512ChartThree c).cycleType.card * 3 := by
    calc
      _ = (Multiset.replicate (order1512ChartThree c).cycleType.card 3).sum :=
        congrArg Multiset.sum hrep
      _ = _ := by simp [Multiset.sum_replicate]
  have hpoints : Fintype.card Order1512Points = 36 := by
    change Fintype.card (Option (Fin 5 × ZMod 7)) = 36
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card]
  have hcount := Perm.card_fixedPoints (order1512ChartThree c)
  rw [← Nat.card_eq_fintype_card, order1512ChartThree_fixedPoints, hpoints, hsum] at hcount
  have hcycles : (order1512ChartThree c).cycleType.card = order1512ChartCycleCount c := by
    by_cases hc : c = 1
    · simp only [order1512ChartFixedCount, order1512ChartCycleCount, hc, ite_true] at hcount ⊢
      omega
    · simp only [order1512ChartFixedCount, order1512ChartCycleCount, hc, ite_false] at hcount ⊢
      omega
  rw [hrep, hcycles]

end Erdos1160
