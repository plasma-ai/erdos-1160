module

public import Erdos1160.SeedThirteenSingleSixtyRows
public import Erdos1160.SeedThirteenSolvableRows

public section

open Finset

namespace Erdos1160.SeedThirteen

@[expose] def remainingSolvableOrders := solvableResidual \ coveredSolvableOrders

@[expose] def remainingNonsolvableOrders :=
  (nonsolvableResidual \ transferZeroOrders) \ singleSixtyOrders

private theorem remove_bounded_orders (s a : Finset ℕ) (f cap : ℕ → ℕ)
    (h : ∀ n ∈ a, f n ≤ cap n) :
    ∑ n ∈ s, f n ≤ (∑ n ∈ s \ a, f n) + ∑ n ∈ a, cap n := by
  have hs : s ⊆ (s \ a) ∪ a := by
    intro n hn
    by_cases ha : n ∈ a
    · exact mem_union_right _ ha
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hn, ha⟩)
  have hd : Disjoint (s \ a) a := disjoint_left.mpr fun _ hn ha => (mem_sdiff.mp hn).2 ha
  exact (sum_le_sum_of_subset (f := f) hs).trans
    ((sum_union hd).le.trans (Nat.add_le_add_left (sum_le_sum h) _))

private theorem solvable_subtotal :
    (∑ n ∈ coveredSolvableOrders, coveredSolvableCap n) = 506977044039339253380740478 := by
  decide +kernel

private theorem single_sixty_subtotal :
    (∑ n ∈ singleSixtyOrders, coveredSingleSixtyCap n) = 12551212326479768039906880 := by
  decide +kernel

private theorem add_subtotals {s b x y z : ℕ}
    (hs : s ≤ x + 506977044039339253380740478) (hzero : b ≤ z)
    (hsixty : z ≤ y + 12551212326479768039906880)
    (h : x + y ≤ 7561843592449194226941800892) :
    s + b ≤ 8081371848815013248362448250 := by omega

/-- Nine solvable orders and eighty-eight nonsolvable orders remain in the
exponent-thirteen comparison. The arithmetic only evaluates the covered rows. -/
theorem finiteCumulative_fourteen_of_after_transfer
    (h : (∑ n ∈ remainingSolvableOrders, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ remainingNonsolvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      7561843592449194226941800892) : FiniteCumulative 14 := by
  apply finiteCumulative_fourteen_of_families
  let f (n : ℕ) := gWith (fun G => Group.IsSolvable G) n
  let b (n : ℕ) := gWith (fun G => ¬ Group.IsSolvable G) n
  have hs := remove_bounded_orders solvableResidual coveredSolvableOrders f coveredSolvableCap
    (fun _ hn => solvable_le_of_mem_coveredSolvableOrders hn)
  have hzero := remove_bounded_orders nonsolvableResidual transferZeroOrders b (fun _ => 0)
    (fun _ hn => (nonsolvable_eq_zero_of_mem_transferZeroOrders hn).le)
  have hsixty := remove_bounded_orders (nonsolvableResidual \ transferZeroOrders) singleSixtyOrders
    b coveredSingleSixtyCap (fun _ hn => nonsolvable_le_of_mem_singleSixtyOrders hn)
  rw [solvable_subtotal] at hs
  rw [single_sixty_subtotal] at hsixty
  simp only [sum_const_zero, add_zero] at hzero
  change (∑ n ∈ remainingSolvableOrders, f n) + (∑ n ∈ remainingNonsolvableOrders, b n) ≤ _ at h
  change (∑ n ∈ solvableResidual, f n) ≤ (∑ n ∈ remainingSolvableOrders, f n) + _ at hs
  change (∑ n ∈ nonsolvableResidual \ transferZeroOrders, b n) ≤
    (∑ n ∈ remainingNonsolvableOrders, b n) + _ at hsixty
  change (∑ n ∈ solvableResidual, f n) + (∑ n ∈ nonsolvableResidual, b n) ≤ _
  exact add_subtotals hs hzero hsixty h

end Erdos1160.SeedThirteen
