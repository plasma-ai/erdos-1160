module

public import Erdos1160.SeedFourteenProperCatalogueLedger
public import Erdos1160.SeedFourteenOrder15360Nonsolvable
import all Erdos1160.SeedFourteenProperCatalogueLedger
import Erdos1160.SeedFourteenPrimeSuccessorExclusions
import Erdos1160.SeedFourteenPrimeSuccessorCaps
import Erdos1160.Order14560Simple
import Erdos1160.Order16020Simple
import Erdos1160.SeedFourteenScreenedInverseFusionRows
import Erdos1160.SeedFourteenSmallSylowActionCaps
import Erdos1160.Order15876Simple

@[expose] public section

open Finset
namespace Erdos1160.SeedFourteen

def closedCatalogueRows : Finset ℕ := [9920, 11016, 11448, 12144, 12180, 13776, 13944, 14560, 14880, 15200, 15360, 15400, 15876, 16020].toFinset

private def closedCatalogueCap : ℕ → ℕ
  | 9920 => 6289290745587323223750
  | 11016 => 181133973412224
  | 11448 => 0
  | 12144 => 20871453452850
  | 12180 => 606917269909182499
  | 13776 => 1847134437584047368
  | 13944 => 238000
  | 14560 => 0
  | 14880 => 29774066360705166069
  | 15200 => 0
  | 15360 => 128384381111285316363642470400
  | 15400 => 13168189440000
  | 15876 => 5239288555980918536097000
  | 16020 => 3268
  | _ => 0

private theorem closedCatalogueCap_sound {n : ℕ} (hn : n ∈ closedCatalogueRows) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ closedCatalogueCap n := by
  simp only [closedCatalogueRows,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [closedCatalogueCap,gWith_order9920_simple_eq_zero,zero_add] using nonsolvable_proper_catalogue_9920
  · simpa only [closedCatalogueCap,gWith_order11016_simple_eq_zero,zero_add] using nonsolvable_proper_catalogue_11016
  · simpa only [closedCatalogueCap,gWith_order11448_simple_eq_zero,zero_add] using nonsolvable_proper_catalogue_11448
  · simpa only [closedCatalogueCap,gWith_order12144_simple_eq_zero,zero_add] using nonsolvable_proper_catalogue_12144
  · exact nonsolvable_proper_catalogue_12180 |>.trans (Nat.add_le_add_right gWith_order12180_simple_le _)
  · simpa only [closedCatalogueCap,gWith_order13776_simple_eq_zero,zero_add] using nonsolvable_proper_catalogue_13776
  · simpa only [closedCatalogueCap,gWith_order13944_simple_eq_zero,zero_add] using nonsolvable_proper_catalogue_13944
  · simpa only [closedCatalogueCap,gWith_order14560_simple_eq_zero,zero_add] using nonsolvable_proper_catalogue_14560
  · exact nonsolvable_proper_catalogue_14880 |>.trans (Nat.add_le_add_right gWith_order14880_simple_le _)
  · simpa only [closedCatalogueCap,gWith_order15200_simple_eq_zero,zero_add] using nonsolvable_proper_catalogue_15200
  · exact nonsolvable_order15360_le
  · exact nonsolvable_proper_catalogue_15400 |>.trans (Nat.add_le_add_right gWith_order15400_simple_le _)
  · simpa only [closedCatalogueCap,gWith_order15876_simple_eq_zero,zero_add] using nonsolvable_proper_catalogue_15876
  · simpa only [closedCatalogueCap,gWith_order16020_simple_eq_zero,zero_add] using nonsolvable_proper_catalogue_16020

theorem closedCatalogueRows_sum_le (R : Finset ℕ) (hR : R ⊆ closedCatalogueRows) :
    (∑ n ∈ R, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 128389626721360376111316733428 :=
  (sum_le_sum (s := R) fun _ h => closedCatalogueCap_sound (hR h)).trans
    ((sum_le_sum_of_subset (f := closedCatalogueCap) hR).trans_eq (by decide +kernel))

theorem remainingCatalogueRows_sum_le (R : Finset ℕ) (hR : R ⊆ properCatalogueRows \ closedCatalogueRows) :
    ∑ n ∈ R, gWith (fun G => ¬ Group.IsSolvable G) n ≤
      (∑ n ∈ R, gWith (fun G => IsSimpleGroup G) n) + 13003771223514799598026861 := by
  have h := sum_le_sum (s := R) (fun _ hn => properCatalogueRow_le (mem_sdiff.mp (hR hn)).1)
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_left ((sum_le_sum_of_subset (f := properCatalogueCharge) hR).trans_eq
    (by decide +kernel)) _)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.closedCatalogueRows_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.closedCatalogueRows_sum_le
