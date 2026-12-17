module

public import Erdos1160.StrictBinaryHeavyCatalogueRemainder

/-! # The high binary-heavy catalogue in the later-power induction -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The four catalogue families at orders with high odd part and high binary valuation. -/
def LaterPowerHeavyCatalogueFamily (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  (165 ≤ (oddPart n).log2 ∧ 5*m < 7*n.factorization 2) ∧ highBinaryHeavyCatalogueClass n G

/-- The full sum of the order-restricted catalogue fits a variable share of the dyadic count. -/
theorem mul_sum_laterPowerHeavyCatalogueFamily_le {M C m L : ℕ}
    (hL : 64*L ≤ 2^m) (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hM : 2*M ≤ m) :
    L*(∑ n ∈ Ico 1 (2^m), gWith (LaterPowerHeavyCatalogueFamily m n) n) ≤ g (2^m) := by
  classical
  have hsum : (∑ n ∈ Ico 1 (2^m), gWith (LaterPowerHeavyCatalogueFamily m n) n) =
      ∑ n ∈ Ico 1 (2^m) with 165 ≤ (oddPart n).log2 ∧ 5*m < 7*n.factorization 2,
        gWith (highBinaryHeavyCatalogueClass n) n := by
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases hn : 165 ≤ (oddPart n).log2 ∧ 5*m < 7*n.factorization 2
    · simp [gWith,LaterPowerHeavyCatalogueFamily,hn]
    · simp [LaterPowerHeavyCatalogueFamily,hn,gWith]
  rw [hsum]
  exact mul_sum_high_binary_heavy_catalogue_le_of_budget hpower
    ((show M ≤ 5*m/7+2 by omega).trans (le_max_right _ _))
    ((Nat.mul_le_mul_left (4*L) hC).trans (by omega))

end Erdos1160

/-- info: 'Erdos1160.mul_sum_laterPowerHeavyCatalogueFamily_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_laterPowerHeavyCatalogueFamily_le
