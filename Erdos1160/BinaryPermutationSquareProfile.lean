module

public import Erdos1160.BinaryPermutationWitness

import Mathlib.Data.Fintype.Card

/-!
# Square data for triangular permutation charts

A checked packed diagonal stores the square of every point. Its iterations
give element order exponents, and its fibers count square roots.
-/

@[expose] public section

namespace Erdos1160
namespace BinaryPermutationChart

variable {n : ℕ}

/-- Check the square of every point against the packed diagonal. -/
abbrev DiagonalChecked (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (squares : ℕ) : Prop :=
  ∀ x : Point n, entry n squares x = c.mulPoint h x x

theorem diagonal_eq_square (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h) (ho : c.OrbitChecked h)
    (squares : ℕ) (hd : c.DiagonalChecked h squares) (x : Point n) :
    letI := c.group h hsq hc ho
    entry n squares x = x ^ 2 := by
  let _ := c.group h hsq hc ho
  rw [pow_two, c.mul_eq_mulPoint h hsq hc ho]
  exact hd x

/-- Count the squarings needed to reach the origin, up to the supplied bound. -/
def squareOrderExponent (squares : ℕ) : ℕ → Point n → ℕ
  | 0, _ => 0
  | k + 1, x =>
    if x = origin n then 0 else (squareOrderExponent squares k (entry n squares x)) + 1

theorem squareOrderExponent_le (squares k : ℕ) (x : Point n) :
    squareOrderExponent squares k x ≤ k := by
  induction k generalizing x with
  | zero => simp [squareOrderExponent]
  | succ k ih =>
    unfold squareOrderExponent
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

private theorem squareOrderExponent_of_orderOf_eq (c : BinaryPermutationChart n)
    (h : c.InversesChecked) (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h)
    (ho : c.OrbitChecked h) (squares : ℕ) (hd : c.DiagonalChecked h squares) (k : ℕ) :
    letI := c.group h hsq hc ho
    ∀ (x : Point n) (e : ℕ), e ≤ k → orderOf x = 2 ^ e →
      squareOrderExponent squares k x = e := by
  let _ := c.group h hsq hc ho
  induction k with
  | zero =>
    intro x e he _
    have he' : e = 0 := Nat.le_zero.mp he
    simp [he', squareOrderExponent]
  | succ k ih =>
    intro x e he horder
    cases e with
    | zero =>
      have hx : x = 1 := orderOf_eq_one_iff.mp (by simpa using horder)
      rw [hx, c.one_eq_origin h hsq hc ho]
      simp [squareOrderExponent]
    | succ e =>
      have hx : x ≠ origin n := by
        intro hzero
        rw [← c.one_eq_origin h hsq hc ho] at hzero
        have hlarge : 0 < 2 ^ e := Nat.two_pow_pos e
        rw [hzero, orderOf_one, pow_succ] at horder
        omega
      have hdiv : 2 ∣ orderOf x := by
        rw [horder, pow_succ]
        exact dvd_mul_left _ _
      have hsquare : orderOf (entry n squares x) = 2 ^ e := by
        rw [c.diagonal_eq_square h hsq hc ho squares hd, orderOf_pow_of_dvd (by decide) hdiv,
          horder, pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      simp [squareOrderExponent, hx, ih _ e (Nat.le_of_succ_le_succ he) hsquare]

/-- The checked squaring count is the base-two exponent of the element order. -/
theorem orderOf_eq_two_pow_squareOrderExponent (c : BinaryPermutationChart n)
    (h : c.InversesChecked) (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h)
    (ho : c.OrbitChecked h) (squares : ℕ) (hd : c.DiagonalChecked h squares) (x : Point n) :
    letI := c.group h hsq hc ho
    orderOf x = 2 ^ (squareOrderExponent squares n x) := by
  let _ := c.group h hsq hc ho
  have hcard : Nat.card (Point n) = 2 ^ n := Nat.card_fin _
  have hdiv := hcard ▸ orderOf_dvd_natCard x
  obtain ⟨e, he, heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  rw [c.squareOrderExponent_of_orderOf_eq h hsq hc ho squares hd n x e he heq]
  exact heq

/-- Count a Boolean predicate on the point coordinates. -/
theorem countP_points_eq_card (p : Point n → Bool) :
    (List.finRange (2 ^ n)).countP p = Nat.card {x : Point n // p x} := by
  unfold Point at p ⊢
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter p),
    List.toFinset_filter, List.toFinset_finRange, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Count the points whose packed square is the given point. -/
def squareRootCount (squares : ℕ) (x : Point n) : ℕ :=
  (List.finRange (2 ^ n)).countP (fun y => entry n squares y == x)

/-- A checked diagonal counts the square roots in the chart group. -/
theorem squareRootCount_eq_natCard (c : BinaryPermutationChart n) (h : c.InversesChecked)
    (hsq : c.SquaresChecked h) (hc : c.CommutatorsChecked h) (ho : c.OrbitChecked h)
    (squares : ℕ) (hd : c.DiagonalChecked h squares) (x : Point n) :
    letI := c.group h hsq hc ho
    squareRootCount squares x = Nat.card {y : Point n // y * y = x} := by
  let _ := c.group h hsq hc ho
  rw [squareRootCount, countP_points_eq_card]
  apply Nat.card_congr ((Equiv.refl (Point n)).subtypeEquiv ?_)
  intro y
  simp [hd y, c.mul_eq_mulPoint h hsq hc ho]

end BinaryPermutationChart
end Erdos1160

/-- info: 'Erdos1160.BinaryPermutationChart.orderOf_eq_two_pow_squareOrderExponent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.BinaryPermutationChart.orderOf_eq_two_pow_squareOrderExponent

/-- info: 'Erdos1160.BinaryPermutationChart.squareRootCount_eq_natCard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.BinaryPermutationChart.squareRootCount_eq_natCard
