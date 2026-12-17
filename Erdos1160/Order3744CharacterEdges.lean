module

public import Erdos1160.Order3744DegreeObstruction

/-!
# Degree constraints for the six character differences at order 3744
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Six consecutive-degree edges are incompatible with the restriction
degree congruences for nontrivial irreducible characters at order 3744. -/
theorem false_of_order3744_character_edges {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℕ) (hmin : ∀ x, 2 ≤ d x) (hd : ∀ x, d x ∣ 3744)
    (a b : Fin 6 → α) (hstep : ∀ i, d (b i) = d (a i) + 1)
    (hcong : ∀ x, (13 : ℤ) ∣ (d x : ℤ) + 2 * ∑ i : Fin 6,
      ((if a i = x then (1 : ℤ) else 0) - (if b i = x then (1 : ℤ) else 0))) : False :=
  Order3744.degreeEdgeObstruction.false_of_edges d hmin hd a b hstep hcong

/-- The integer conditions needed from the six restriction multiplicities,
with the trivial representation omitted. -/
theorem false_of_order3744_character_differences {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℕ) (hmin : ∀ x, 2 ≤ d x) (hd : ∀ x, d x ∣ 3744)
    (u : Fin 6 → α → ℤ) (hnorm : ∀ i, ∑ x, u i x ^ 2 = 2)
    (hweight : ∀ i, ∑ x, (d x : ℤ) * u i x = -1)
    (hcong : ∀ x, (13 : ℤ) ∣ (d x : ℤ) + 2 * ∑ i, u i x) : False :=
  Order3744.degreeEdgeObstruction.false_of_differences d hmin hd u hnorm hweight hcong

end Erdos1160
