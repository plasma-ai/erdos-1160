module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The leading monomials of linear multiples

Distinct monomials can have at most one common multiple obtained by
multiplying each by one variable. This gives a lower bound on the number
of distinct leading monomials among linear multiples of quadratic forms.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The exponent vectors obtained by multiplying a monomial by one variable. -/
def linearMonomialMultiples {d : ℕ} (u : Fin d → ℕ) : Finset (Fin d → ℕ) :=
  (univ : Finset (Fin d)).image (fun i => u + Pi.single i 1)

private theorem card_linearMonomialMultiples {d : ℕ} (u : Fin d → ℕ) :
    (linearMonomialMultiples u).card = d := by
  unfold linearMonomialMultiples
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j he
  have he' : (Pi.single i 1 : Fin d → ℕ) = Pi.single j 1 := add_left_cancel he
  by_contra hij
  have hi := congrFun he' i
  simp [hij] at hi

private theorem card_linearMonomialMultiples_inter_le_one {d : ℕ} {u v : Fin d → ℕ}
    (huv : u ≠ v) : (linearMonomialMultiples u ∩ linearMonomialMultiples v).card ≤ 1 := by
  apply card_le_one.mpr
  intro z hz z' hz'
  obtain ⟨hzu, hzv⟩ := mem_inter.mp hz
  obtain ⟨hz'u, hz'v⟩ := mem_inter.mp hz'
  obtain ⟨i, _, rfl⟩ := mem_image.mp hzu
  obtain ⟨j, _, hij⟩ := mem_image.mp hzv
  obtain ⟨i', _, rfl⟩ := mem_image.mp hz'u
  obtain ⟨j', _, hij'⟩ := mem_image.mp hz'v
  have hne : i ≠ j := fun h => huv (add_right_cancel (h ▸ hij.symm))
  have hi : u i + 1 = v i := by
    simpa only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero] using
      congrFun hij.symm i
  have heq : i' = i := by
    by_contra h
    have hi' := congrFun hij'.symm i
    simp only [Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h), add_zero] at hi'
    omega
  rw [heq]

/-- Among all products of a monomial in `S` with a single variable, at most
one overlap per pair of input monomials needs to be subtracted. -/
theorem linear_monomial_multiples_card_add_pair_count {d : ℕ} (S : Finset (Fin d → ℕ)) :
    d * S.card ≤ (S.biUnion linearMonomialMultiples).card + S.card.choose 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert u S hu ih =>
    let U := S.biUnion linearMonomialMultiples
    let V := linearMonomialMultiples u
    have hinter : (V ∩ U).card ≤ S.card := by
      have hsub : V ∩ U ⊆ S.biUnion (fun v => V ∩ linearMonomialMultiples v) := by
        intro x hx
        obtain ⟨hxV, hxU⟩ := mem_inter.mp hx
        obtain ⟨v, hv, hxv⟩ := mem_biUnion.mp hxU
        exact mem_biUnion.mpr ⟨v, hv, mem_inter.mpr ⟨hxV, hxv⟩⟩
      calc
        _ ≤ _ := card_le_card hsub
        _ ≤ ∑ v ∈ S, (V ∩ linearMonomialMultiples v).card := card_biUnion_le
        _ ≤ ∑ _v ∈ S, 1 := sum_le_sum fun v hv =>
          card_linearMonomialMultiples_inter_le_one (fun h => hu (h.symm ▸ hv))
        _ = _ := by simp
    have hc := card_union_add_card_inter V U
    change (V ∪ U).card + (V ∩ U).card = V.card + U.card at hc
    rw [show V.card = d from card_linearMonomialMultiples u] at hc
    rw [card_insert_of_notMem hu, biUnion_insert, Nat.mul_succ,
      Nat.choose_succ_succ', Nat.choose_one_right]
    change d * S.card + d ≤ (V ∪ U).card + (S.card + S.card.choose 2)
    change d * S.card ≤ U.card + S.card.choose 2 at ih
    omega

end Erdos1160

/-- info: 'Erdos1160.linear_monomial_multiples_card_add_pair_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.linear_monomial_multiples_card_add_pair_count
