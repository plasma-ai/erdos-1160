module

public import Erdos1160.CumulativeFourteenAfterPrimeBinaryOrders
public import Erdos1160.Order9216CoreCount
public import Erdos1160.Order13824SolvableCount
public import Erdos1160.Order15360Count

public section

open Finset

namespace Erdos1160.SeedFourteen

@[expose] def remainingSolvableOrders : Finset ℕ := {9216, 13824, 15360} ∪ primeBinaryOrders

theorem remainingSolvableOrders_solvable_sum_le :
    (∑ n ∈ remainingSolvableOrders, gWith (fun G => Group.IsSolvable G) n) ≤ 1113775448330759723794939477094777991 := by
  let f := gWith (fun G => Group.IsSolvable G)
  have hsmall : ∑ n ∈ ({9216, 13824, 15360} : Finset ℕ), f n ≤
      1079055245535335402558212247124333703 := by
    simp only [sum_insert (by decide : 9216 ∉ ({13824, 15360} : Finset ℕ)),
      sum_insert (by decide : 13824 ∉ ({15360} : Finset ℕ)), sum_singleton]
    exact Nat.add_le_add order9216_solvable_count_le (Nat.add_le_add order13824_solvable_count_le
      gWith_order15360_solvable_le)
  rw [remainingSolvableOrders, sum_union (by decide : Disjoint ({9216, 13824, 15360} : Finset ℕ) primeBinaryOrders)]
  exact Nat.add_le_add hsmall primeBinaryOrders_solvable_sum_le

private theorem after_solvable_rows_budget (s : Finset ℕ) (v : ℕ)
    (h : 2 * ((∑ n ∈ s \ remainingSolvableOrders, gWith (fun G => Group.IsSolvable G) n) + v) ≤
      7819138794022460029327228273494592776) :
    2 * ((∑ n ∈ s, gWith (fun G => Group.IsSolvable G) n) + v) ≤ 10046689690683979476917107227684148758 := by
  let f := gWith (fun G => Group.IsSolvable G)
  have hs := sum_inter_add_sum_sdiff s remainingSolvableOrders f
  have hc := (sum_le_sum_of_subset (f := f)
    (inter_subset_right : s ∩ remainingSolvableOrders ⊆ remainingSolvableOrders)).trans remainingSolvableOrders_solvable_sum_le
  change 2 * ((∑ n ∈ s \ remainingSolvableOrders, f n) + v) ≤ _ at h
  change 2 * ((∑ n ∈ s, f n) + v) ≤ _
  omega

/-- Discharge the five remaining explicit solvable orders from the weighted comparison. -/
theorem finiteCumulative_fifteen_of_after_solvable_rows
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042)
    (h₁₄ : 2 * ((∑ n ∈ ((solvableResidual \ certifiedTransferOrders) \ certifiedChiefOrders) \ remainingSolvableOrders,
      gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ ((nonsolvableResidual \ certifiedTransferOrders) \ excludedSylowOrders) \ smallSocleOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n)) ≤ 7819138794022460029327228273494592776) : FiniteCumulative 15 :=
  finiteCumulative_fifteen_of_after_sylow_rows hprev (after_solvable_rows_budget _ _ h₁₄)

private theorem weighted_sdiff_of_cover (s t : Finset ℕ) (v z : ℕ) (hs : s ⊆ t)
    (h : 2 * v ≤ z) : 2 * ((∑ n ∈ s \ t, gWith (fun G => Group.IsSolvable G) n) + v) ≤ z := by
  rw [Finset.sdiff_eq_empty_iff_subset.mpr hs, Finset.sum_empty, zero_add]
  exact h

/-- A numerical coverage certificate for the solvable residue leaves a single nonsolvable subtotal. -/
theorem finiteCumulative_fifteen_of_nonsolvable_rows_of_solvable_cover
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042)
    (hcover : (solvableResidual \ certifiedTransferOrders) \ certifiedChiefOrders ⊆ remainingSolvableOrders)
    (hn : 2 * (∑ n ∈ ((nonsolvableResidual \ certifiedTransferOrders) \ excludedSylowOrders) \ smallSocleOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 7819138794022460029327228273494592776) :
    FiniteCumulative 15 :=
  finiteCumulative_fifteen_of_after_solvable_rows hprev (weighted_sdiff_of_cover _ _ _ _ hcover hn)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_solvable_rows' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_solvable_rows
