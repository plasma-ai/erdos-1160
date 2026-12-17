module

public import Erdos1160.FifteenSingleSocleSubtotal
public import Erdos1160.FrobeniusSimpleOrderSieve
import all Erdos1160.SeedFourteenTwoSocleRows

/-! # Binary Frobenius witnesses in the exponent-fifteen subtotal -/

public section

open Finset

namespace Erdos1160.FiniteRange

theorem gWith_nonsolvable_eq_zero_of_no_binary_witness {n : ℕ} (hn : ¬ HasFrobeniusPrimeWitness n 2) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  change (classesWith (fun G => ¬ Group.IsSolvable G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ _)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, hns⟩, rfl⟩
  exact hns (isSolvable_of_no_frobenius_binary_witness G (hG.symm ▸ hn))

theorem fifteen_no_binary_witness_rows {n : ℕ} (hn : n ∈ ({19136, 24200, 32120} : Finset ℕ)) :
    ¬ HasFrobeniusPrimeWitness n 2 := by
  simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl <;> decide +kernel

theorem sum_single_socle_eq_filter_binary_witness (s : Finset ℕ) :
    (∑ n ∈ s, dyadicRowWeight 13 n * gWith SeedFourteen.HasSimpleRadicalSocle n) =
      ∑ n ∈ s.filter (fun n => HasFrobeniusPrimeWitness n 2),
        dyadicRowWeight 13 n * gWith SeedFourteen.HasSimpleRadicalSocle n := by
  symm
  apply sum_subset (filter_subset ..)
  intro n hn hout
  have hw : ¬ HasFrobeniusPrimeWitness n 2 := fun h => hout (mem_filter.mpr ⟨hn, h⟩)
  have hs : gWith SeedFourteen.HasSimpleRadicalSocle n ≤ gWith (fun G => ¬ Group.IsSolvable G) n :=
    Higman.gWith_le_of_order_cover fun _ _ h => h.1
  rw [gWith_nonsolvable_eq_zero_of_no_binary_witness hw] at hs
  rw [Nat.le_zero.mp hs, mul_zero]

/-- The remaining single-socle subtotal only uses orders with a binary Frobenius witness. -/
theorem cumulative_fifteen_lt_of_binary_witness_single_socle_subtotal
    (hcount : (∑ n ∈ ((fifteenUnpaidCandidateOrders.filter SeedFourteen.remainingNonsolvable) \
        fifteenPaidNonsolvableOrders).filter (fun n => HasFrobeniusPrimeWitness n 2),
        dyadicRowWeight 13 n * gWith SeedFourteen.HasSimpleRadicalSocle n) ≤
      38422369760812955181901706144845408621067417638) :
    ∑ n ∈ Ico 1 (2 ^ 15), g n < g (2 ^ 15) := by
  apply cumulative_fifteen_lt_of_unpaid_single_socle_subtotal
  rw [sum_single_socle_eq_filter_binary_witness]
  exact hcount

end Erdos1160.FiniteRange

/-- info: 'Erdos1160.FiniteRange.fifteen_no_binary_witness_rows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.fifteen_no_binary_witness_rows

/-- info: 'Erdos1160.FiniteRange.cumulative_fifteen_lt_of_binary_witness_single_socle_subtotal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.FiniteRange.cumulative_fifteen_lt_of_binary_witness_single_socle_subtotal
