module

public import Erdos1160.CumulativeThirteen
public import Erdos1160.CumulativeFourteenSolvableCoverage
public import Erdos1160.SeedFourteenNonsolvableResidualCoverage
public import Erdos1160.SeedFourteenClosedCatalogueRows

/-! # The exponent-fourteen subtotal after the checked catalogue bounds -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

/-- The orders whose full nonsolvable counts still enter the comparison. -/
def finalNonsolvableOrders : Finset ℕ :=
  (remainingNonsolvableOrders \ closedCatalogueRows) \ properCatalogueRows

/-- Only the full-order simple groups remain at these orders. -/
def finalSimpleOrders : Finset ℕ :=
  (remainingNonsolvableOrders \ closedCatalogueRows) ∩ properCatalogueRows

theorem card_finalNonsolvableOrders : finalNonsolvableOrders.card = 44 := by decide +kernel

theorem card_finalSimpleOrders : finalSimpleOrders.card = 29 := by decide +kernel

private theorem remainingNonsolvableOrders_sum_le :
    (∑ n ∈ remainingNonsolvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      (∑ n ∈ finalNonsolvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) +
      (∑ n ∈ finalSimpleOrders, gWith (fun G => IsSimpleGroup G) n) +
      128402630492583890910914760289 := by
  let S := remainingNonsolvableOrders
  let T := S \ closedCatalogueRows
  let f (n : ℕ) := gWith (fun G => ¬ Group.IsSolvable G) n
  let gSimple (n : ℕ) := gWith (fun G => IsSimpleGroup G) n
  have hclosed := closedCatalogueRows_sum_le (S ∩ closedCatalogueRows) inter_subset_right
  have hproper : finalSimpleOrders ⊆ properCatalogueRows \ closedCatalogueRows := by
    intro n hn
    obtain ⟨ht, hp⟩ := mem_inter.mp hn
    exact mem_sdiff.mpr ⟨hp, (mem_sdiff.mp ht).2⟩
  have hsimple := remainingCatalogueRows_sum_le finalSimpleOrders hproper
  change (∑ n ∈ S ∩ closedCatalogueRows, f n) ≤ _ at hclosed
  change (∑ n ∈ T ∩ properCatalogueRows, f n) ≤ (∑ n ∈ finalSimpleOrders, gSimple n) + _ at hsimple
  change (∑ n ∈ S, f n) ≤ (∑ n ∈ T \ properCatalogueRows, f n) +
    (∑ n ∈ finalSimpleOrders, gSimple n) + _
  rw [← sum_inter_add_sum_sdiff S closedCatalogueRows f]
  change (∑ n ∈ S ∩ closedCatalogueRows, f n) + (∑ n ∈ T, f n) ≤ _
  rw [← sum_inter_add_sum_sdiff T properCatalogueRows f]
  omega

/-- The exponent-fourteen comparison follows from the remaining nonsolvable and simple subtotals. -/
theorem finiteCumulative_fifteen_of_final_catalogue
    (hfinal : (∑ n ∈ finalNonsolvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) +
      (∑ n ∈ finalSimpleOrders, gWith (fun G => IsSimpleGroup G) n) ≤
        3909569268607647057940573182612692339) : FiniteCumulative 15 := by
  apply finiteCumulative_fifteen_of_remaining_nonsolvable SeedThirteen.residual_sum_le_of_final_simple_counts
  let S := ((nonsolvableResidual \ certifiedTransferOrders) \ excludedSylowOrders) \ smallSocleOrders
  let T := S \ eightSocleRows
  let f (n : ℕ) := gWith (fun G => ¬ Group.IsSolvable G) n
  have hrest := sum_le_sum_of_subset (f := f) nonsolvableResidual_subset_remainingNonsolvableOrders
  have hcross := nonsolvable_sum_le_sdiff_crossSylowOrders T
  have hcat := remainingNonsolvableOrders_sum_le
  change (∑ n ∈ remainingNonsolvableOrders, f n) ≤
    (∑ n ∈ finalNonsolvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) +
      (∑ n ∈ finalSimpleOrders, gWith (fun G => IsSimpleGroup G) n) +
      128402630492583890910914760289 at hcat
  change (∑ n ∈ T \ crossSylowOrders, f n) ≤ ∑ n ∈ remainingNonsolvableOrders, f n at hrest
  change (∑ n ∈ T, f n) ≤ (∑ n ∈ T \ crossSylowOrders, f n) + 42788784 at hcross
  have ht : 2 * (0 + ∑ n ∈ S \ eightSocleRows, f n) ≤
      7819138794020555101048928187140482824 := by
    change 2 * (0 + ∑ n ∈ T, f n) ≤ _
    omega
  have hfull := nonsolvable_weighted_sdiff_eightSocleRows S 0 _ ht
  simpa only [zero_add] using hfull

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_final_catalogue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_final_catalogue
