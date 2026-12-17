module

public import Erdos1160.CumulativeFourteenAfterSylowRows
public import Erdos1160.SeedFourteenCoprimeSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows

public section
open Finset
namespace Erdos1160.SeedFourteen

noncomputable def eightSocleRows : Finset ℕ := insert 13104 (insert 13680 affineSocleRows)

theorem eightSocleRows_weighted_le : 2 * (∑ n ∈ eightSocleRows,
    gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1904928278300086354109952 := by
  rw [eightSocleRows,sum_insert (by decide +kernel),sum_insert (by decide +kernel)]
  have h₁ := affineSocleRows_weighted_le
  have h₂ := nonsolvable_coprime_13104
  have h₃ := nonsolvable_coprime_13680
  omega

theorem nonsolvable_weighted_sdiff_eightSocleRows (s : Finset ℕ) (v b : ℕ)
    (h : 2 * (v + ∑ n ∈ s \ eightSocleRows, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ b) :
    2 * (v + ∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      b + 1904928278300086354109952 := by
  let f := fun n => gWith (fun G => ¬ Group.IsSolvable G) n
  have hs := sum_inter_add_sum_sdiff s eightSocleRows f
  have hc := sum_le_sum_of_subset (f := f) (inter_subset_right : s ∩ eightSocleRows ⊆ eightSocleRows)
  have ht := eightSocleRows_weighted_le
  change 2 * (∑ n ∈ eightSocleRows, f n) ≤ _ at ht
  change 2 * (v + ∑ n ∈ s \ eightSocleRows, f n) ≤ b at h
  change 2 * (v + ∑ n ∈ s, f n) ≤ _
  omega

theorem finiteCumulative_fifteen_of_after_eight_socle_rows
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042)
    (h₁₄ : 2 * ((∑ n ∈ (solvableResidual \ certifiedTransferOrders) \ certifiedChiefOrders,
      gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ (((nonsolvableResidual \ certifiedTransferOrders) \ excludedSylowOrders) \ smallSocleOrders) \ eightSocleRows,
      gWith (fun G => ¬ Group.IsSolvable G) n)) ≤ 10046689690682074548638807141330038806) : FiniteCumulative 15 :=
  finiteCumulative_fifteen_of_after_sylow_rows hprev
    (nonsolvable_weighted_sdiff_eightSocleRows _ _ _ h₁₄)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_eight_socle_rows' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_after_eight_socle_rows
