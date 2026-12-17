module

public import Erdos1160.CentralPrimeSubgroup
public import Erdos1160.PrimeSquareAndFifteen
import all Erdos1160.OrderTwicePrimeSquare

/-!
# Central quotients of groups of prime-cube order

A central subgroup of order `p` in a group of order `p^3` leaves a
quotient of order `p^2`. The prime-square classification gives the
cyclic and elementary abelian quotient models.
-/

@[expose] public section

namespace Erdos1160

/-- A group of order `p^3` has a central subgroup of order `p` with
quotient of order `p^2`. -/
theorem exists_central_prime_square_quotient {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ 3) :
    ∃ Z : Subgroup G, Z ≤ Subgroup.center G ∧ Nat.card Z = p ∧ Nat.card (G ⧸ Z) = p ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : p ∣ Nat.card (⊤ : Subgroup G) := by
    rw [Subgroup.card_top, hG]
    exact dvd_pow_self _ (by decide)
  obtain ⟨Z, hcard, hcenter, _⟩ :=
    exists_central_prime_le_normal (IsPGroup.of_card hG) (⊤ : Subgroup G) hdiv
  refine ⟨Z, hcenter, hcard, ?_⟩
  have h := Z.card_eq_card_quotient_mul_card_subgroup
  rw [hG, hcard, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right hp.pos h.symm

/-- A group of order `p^2` has the cyclic or elementary abelian model. -/
theorem mulEquiv_prime_square_models {G : Type} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
      Nonempty (G ≃* Multiplicative (ZMod p × ZMod p)) :=
  order_prime_square_models hp (FiniteGrp.of G) hG

end Erdos1160

/-- info: 'Erdos1160.exists_central_prime_square_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_central_prime_square_quotient

/-- info: 'Erdos1160.mulEquiv_prime_square_models' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mulEquiv_prime_square_models
