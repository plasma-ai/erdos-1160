module

public import Erdos1160.CumulativeFourteenAfterSylowRows
public import Erdos1160.Order10240Count
public import Erdos1160.Order14336Count

public section

open Finset

namespace Erdos1160.SeedFourteen

@[expose] def primeBinaryOrders : Finset ℕ := {10240, 14336}

theorem primeBinaryOrders_solvable_sum_le :
    (∑ n ∈ primeBinaryOrders, gWith (fun G => Group.IsSolvable G) n) ≤ 34720202795424321236727229970444288 := by
  have h := (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1)
    (classes_finite 10240) : gWith (fun G => Group.IsSolvable G) 10240 ≤ g 10240).trans
    order10240_le
  simp only [primeBinaryOrders, sum_insert (by decide : 10240 ∉ ({14336} : Finset ℕ)), sum_singleton]
  exact Nat.add_le_add h order14336_solvable_count_le

private theorem after_prime_binary_budget (s : Finset ℕ) (v : ℕ)
    (h : 2 * ((∑ n ∈ s \ primeBinaryOrders, gWith (fun G => Group.IsSolvable G) n) + v) ≤
      9977249285093130834443652767743260182) :
    2 * ((∑ n ∈ s, gWith (fun G => Group.IsSolvable G) n) + v) ≤ 10046689690683979476917107227684148758 := by
  let f := gWith (fun G => Group.IsSolvable G)
  have hs := sum_inter_add_sum_sdiff s primeBinaryOrders f
  have hc := (sum_le_sum_of_subset (f := f)
    (inter_subset_right : s ∩ primeBinaryOrders ⊆ primeBinaryOrders)).trans primeBinaryOrders_solvable_sum_le
  change 2 * ((∑ n ∈ s \ primeBinaryOrders, f n) + v) ≤ _ at h
  change 2 * ((∑ n ∈ s, f n) + v) ≤ _
  omega

/-- Discharge the solvable rows at orders 10240 and 14336 from the weighted comparison. -/
theorem finiteCumulative_fifteen_of_after_prime_binary_orders
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042)
    (h₁₄ : 2 * ((∑ n ∈ ((solvableResidual \ certifiedTransferOrders) \ certifiedChiefOrders) \ primeBinaryOrders,
      gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ ((nonsolvableResidual \ certifiedTransferOrders) \ excludedSylowOrders) \ smallSocleOrders,
      gWith (fun G => ¬ Group.IsSolvable G) n)) ≤ 9977249285093130834443652767743260182) : FiniteCumulative 15 :=
  finiteCumulative_fifteen_of_after_sylow_rows hprev (after_prime_binary_budget _ _ h₁₄)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_prime_binary_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_prime_binary_orders
