module

public import Erdos1160.CoprimeSylowAutomorphismProduct
public import Erdos1160.SolvableOddAutomorphism
public import Erdos1160.TwiceOddOrderCount
import OddOrder.FeitThompson

/-! # The cost of doubling an odd order -/

public section

set_option autoImplicit false

open Finset

namespace Erdos1160

private theorem g_two_mul_odd_le_of_sylow_cap {q B : ℕ} (hq : Odd q)
    (hcap : ∀ K : FiniteGrp.{0}, Nat.card K = q → ∀ S : Sylow 2 (MulAut K),
      Nat.card S ≤ B) : g (2 * q) ≤ B * g q := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  let K := FiniteGrp.of (Multiplicative (ZMod q))
  have hK : Nat.card K = q := (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod q)
  apply (g_two_mul_odd_le_of_sylow_with_exception (E := 0) hq.not_two_dvd_nat K hK ?_).trans_eq
    (Nat.add_zero _)
  intro H hH
  let S : Sylow 2 (MulAut H) := default
  have hA : Nat.card {s : S // s ^ 2 = 1} ≤ B :=
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (hcap H hH S)
  exact ⟨S, by simpa only [Nat.add_zero] using hA, fun _ => hA⟩

/-- At twice an odd order, the number of groups is at most the odd-order
group count times the square of the odd order. -/
theorem g_two_mul_odd_le_square_mul {q : ℕ} (hq : Odd q) :
    g (2 * q) ≤ q ^ 2 * g q := by
  apply g_two_mul_odd_le_of_sylow_cap hq
  intro K hK S
  have hodd : Odd (Nat.card K) := hK.symm ▸ hq
  let : Group.IsSolvable K := OddOrder.feitThompson (G := K) hodd
  simpa only [hK] using card_sylow_two_mulAut_odd_solvable_le hodd S

/-- The two-parts of the individual linear group orders give a sharper
multiplier when the prime factorization is known. -/
theorem g_two_mul_odd_le_sylow_product {q : ℕ} (hq : Odd q) :
    g (2 * q) ≤ (∏ p ∈ q.primeFactors, sylowLinearBound 2 p (q.factorization p)) * g q := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply g_two_mul_odd_le_of_sylow_cap hq
  intro K hK S
  simpa only [hK] using card_sylow_mulAut_le_prod_linear_of_not_dvd_card
    (hK.symm ▸ hq.not_two_dvd_nat) S

end Erdos1160

/-- info: 'Erdos1160.g_two_mul_odd_le_square_mul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_mul_odd_le_square_mul
