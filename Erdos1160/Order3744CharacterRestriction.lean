module

public import Erdos1160.Order3744CharacterEdges
public import Erdos1160.PairedPrimeCharacterRows

/-!
# The order-3744 simple-group obstruction from restriction to order thirteen
-/

@[expose] public section

open Finset

namespace Erdos1160

theorem false_of_order3744_cyclic_restriction_rows
    {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G]
    (hG : Nat.card G = 3744) (x : G) (hx : x ≠ 1)
    (m₀ : Irr G → ℕ) (m : Fin 6 → Irr G → ℕ)
    (hdegree : ∀ χ, χ.degreeNat = m₀ χ + 2 * ∑ i, m i χ)
    (hvalue : ∀ χ, (∀ i, m i χ = 0) → χ x = (m₀ χ : ℂ))
    (hnorm : ∀ i, ∑ χ, ((m₀ χ : ℤ) - m i χ) ^ 2 = 3)
    (hweight : ∀ i, ∑ χ, (χ.degreeNat : ℤ) * ((m₀ χ : ℤ) - m i χ) = 0) :
    False :=
  Order3744.degreeEdgeObstruction.false_of_cyclic_restriction_rows (by decide) hG x hx
    m₀ m hdegree hvalue hnorm hweight

end Erdos1160
