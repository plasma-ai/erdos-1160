module

public import Erdos1160.CumulativeFourteenFinalCatalogue
public import Erdos1160.SeedFourteenMarkedCatalogueLedger
import Erdos1160.Order10080Simple
import Erdos1160.Order10752NonsolvableCount
import Erdos1160.Order10800Simple
import Erdos1160.Order10920Nonsolvable
import Erdos1160.Order11340SimpleCount
import Erdos1160.Order11520NonsolvableFull
import Erdos1160.Order11628Simple
import Erdos1160.Order11700Simple
import Erdos1160.Order11880NonsolvableCount
import Erdos1160.Order12096NonsolvableFull
import Erdos1160.Order12240Simple
import Erdos1160.Order12432Simple
import Erdos1160.Order13200Simple
import Erdos1160.Order13440Nonsolvable
import Erdos1160.Order13608Nonsolvable
import Erdos1160.Order13800SimpleCount
import Erdos1160.Order14112NonsolvableCount
import Erdos1160.Order14400Simple
import Erdos1160.Order14700Simple
import Erdos1160.Order15840Nonsolvable
import Erdos1160.Order15960Nonsolvable
import Erdos1160.Order16128NonsolvableCount
import Erdos1160.Order16200Simple
import Erdos1160.Order16320NonsolvableCount
import Erdos1160.Order8580Simple
import Erdos1160.Order8640EvenNonsolvableCount
import Erdos1160.Order9072NonsolvableCount
import Erdos1160.Order9360Nonsolvable
import Erdos1160.Order9504Simple
import Erdos1160.Order9600Simple
import Erdos1160.Order9828SimpleCount
import Erdos1160.Order9900Simple
import Erdos1160.OrderElevenThreeSocleCounts
import Erdos1160.SeedFourteenCentralizingFixedRows
import Erdos1160.SeedFourteenElevenThreeRows
import Erdos1160.SeedFourteenLinkedNormalizerRows
import Erdos1160.SeedFourteenLinkedPrimeLifts
import Erdos1160.SeedFourteenOrder10944
import Erdos1160.SeedFourteenOrder11200
import Erdos1160.SeedFourteenOrder12600
import Erdos1160.SeedFourteenOrder12672
import Erdos1160.SeedFourteenOrder14000
import Erdos1160.SeedFourteenOrder14592
import Erdos1160.SeedFourteenOrder14784
import Erdos1160.SeedFourteenOrder15120
import Erdos1160.SeedFourteenOrder15444
import Erdos1160.SeedFourteenOrder16380
import Erdos1160.SeedFourteenScreenedSharedActions
import Erdos1160.SeedFourteenSharedLineRows
import Erdos1160.SeedFourteenSharedSylowActions
import Erdos1160.SeedFourteenSquareSylowLifts
import Erdos1160.SeedFourteenThirteenCycleRows
import Erdos1160.SeedFourteenThirteenPairCatalogue
import Erdos1160.SeedFourteenTransitive15600
import Erdos1160.SeedFourteenTwicePrimeSylowRows
import Erdos1160.SeedFourteenUncommonProperRows

/-! # The exponent-fourteen subtotal after the checked Sylow counts -/

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192

def checkedNonsolvableOrders : Finset ℕ :=
  {8400, 8640, 9072, 9240, 9360, 10296, 10752, 10920, 10944, 11088,
    11200, 11232, 11760, 11880, 12096, 12480, 12600, 12672, 13200, 13440,
    13608, 13728, 13860, 14000, 14040, 14112, 14592, 14784, 14976, 15444,
    15600, 15840, 15960, 16128, 16320, 16380}

def checkedSimpleOrders : Finset ℕ :=
  {8424, 8580, 8800, 9000, 9408, 9504, 9520, 9600, 9720, 9828,
    9900, 10080, 10208, 10500, 10584, 10800, 11100, 11340, 11520, 11628,
    11700, 12000, 12240, 12320, 12432, 12636, 13500, 13800, 14080, 14400,
    14700, 14904, 15120, 15288, 15312, 16200}

/-- Orders still requiring a full nonsolvable count. -/
def remainingCatalogueNonsolvableOrders : Finset ℕ :=
  (finalNonsolvableOrders \ checkedNonsolvableOrders) \ markedCatalogueRows

/-- Orders still requiring only a full-order simple count. -/
def remainingCatalogueSimpleOrders : Finset ℕ :=
  (finalSimpleOrders ∪ markedCatalogueRows) \ checkedSimpleOrders

theorem card_remainingCatalogueNonsolvableOrders : remainingCatalogueNonsolvableOrders.card = 1 := by
  decide +kernel

theorem card_remainingCatalogueSimpleOrders : remainingCatalogueSimpleOrders.card = 0 := by
  decide +kernel

private def checkedNonsolvableCap : ℕ → ℕ
  | 8400 => 1298982368914469409983609909854328
  | 8640 => 1103722119370911442888791301699225531
  | 9072 => 3452950284474440524787977066048
  | 9240 => 690655175256
  | 9360 => 167261091119613340644360584577
  | 10752 => 20274518966691602555010401414676480
  | 10920 => 88043733432
  | 10944 => 104732873507076919482061651968000
  | 11088 => 6197846977576
  | 11200 => 139745591765600509126036684800
  | 11232 => 358850853253560059612832
  | 11760 => 206154102906139130586899692511912
  | 11880 => 19377031101386768
  | 12096 => 9044266048815805813449957446206736
  | 12480 => 1038892388719321279711384472721
  | 12600 => 280644915262898628735393722283925961
  | 13200 => 669791922064496
  | 13440 => 1936502742925953827489678974612367
  | 13608 => 5835656465037157314202652761026
  | 13860 => 34932776
  | 14040 => 7626689710605412617296003894
  | 14112 => 279345220324268008
  | 14784 => 1363065347897281984
  | 15600 => 124039596174130409115258231885832
  | 15840 => 8891265054825915799282083505051
  | 15960 => 953942400
  | 16128 => 74011418314382900625639178402570551
  | 16320 => 90849904518572339778480
  | 16380 => 34604168
  | _ => 0

private theorem checkedNonsolvableOrders_sum_le :
    (∑ n ∈ checkedNonsolvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1491387183046143505389358942712273991 := by
  calc
    _ ≤ ∑ n ∈ checkedNonsolvableOrders, checkedNonsolvableCap n := by
      apply sum_le_sum
      intro n hn
      simp only [checkedNonsolvableOrders, mem_insert, mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nonsolvable_order8400_le
      · exact nonsolvable_order8640_le_even
      · exact nonsolvable_order9072_le
      · exact nonsolvable_order9240_le
      · exact nonsolvable_order9360_le
      · exact nonsolvable_le_simple_10296.trans_eq gWith_order10296_simple_eq_zero
      · exact gWith_order10752_nonsolvable_le
      · exact nonsolvable_order10920_le
      · exact nonsolvable_le_10944
      · exact nonsolvable_orders_11088_and_11232_le.1
      · exact nonsolvable_le_11200
      · exact nonsolvable_orders_11088_and_11232_le.2
      · exact nonsolvable_order11760_le
      · exact nonsolvable_order11880_le
      · exact gWith_order12096_nonsolvable_unconditional_le
      · exact nonsolvable_thirteen_catalogue_12480
      · exact Order12600.gWith_order12600_nonsolvable_le
      · exact nonsolvable_zero_12672.le
      · exact nonsolvable_order13200_le
      · exact nonsolvable_order13440_le
      · exact nonsolvable_order13608_le
      · exact nonsolvable_le_simple_13728.trans_eq gWith_order13728_simple_eq_zero
      · exact nonsolvable_order13860_le
      · exact nonsolvable_zero_14000.le
      · exact nonsolvable_thirteen_catalogue_14040
      · exact nonsolvable_catalogue_14112
      · exact nonsolvable_zero_14592.le
      · exact nonsolvable_le_14784
      · exact nonsolvable_le_simple_14976.trans_eq gWith_order14976_simple_eq_zero
      · exact nonsolvable_zero_15444.le
      · exact nonsolvable_transitive_le_15600
      · exact nonsolvable_order15840_le
      · exact nonsolvable_order15960_le
      · exact gWith_order16128_nonsolvable_le
      · exact gWith_order16320_nonsolvable_le
      · exact nonsolvable_le_16380
    _ = _ := by decide +kernel

private def checkedSimpleCap : ℕ → ℕ
  | 9600 => 0
  | 9828 => 10640780605471889341497600
  | 10080 => 0
  | 10800 => 0
  | 11340 => 169523465559908511074556789453120
  | 11520 => 44183859061584440365731663043362255
  | 12000 => 1420653834332185600
  | 13500 => 2859571880895625560064
  | 13800 => 18174407807933446339650288852992
  | 14400 => 0
  | 15120 => 4953615037989573023204058327525120
  | 16200 => 0
  | _ => 0

private theorem checkedSimpleOrders_sum_le :
    (∑ n ∈ checkedSimpleOrders, gWith (fun G => IsSimpleGroup G) n) ≤ 49325171983585496944356547748436751 := by
  calc
    _ ≤ ∑ n ∈ checkedSimpleOrders, checkedSimpleCap n := by
      apply sum_le_sum
      intro n hn
      simp only [checkedSimpleOrders, mem_insert, mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact gWith_order8424_simple_eq_zero.le
      · exact gWith_order8580_simple_eq_zero.le
      · exact gWith_order8800_simple_eq_zero.le
      · exact gWith_order9000_simple_eq_zero.le
      · exact gWith_order9408_simple_eq_zero.le
      · exact gWith_order9504_simple_eq_zero.le
      · exact gWith_order9520_simple_eq_zero.le
      · exact gWith_order9600_simple_eq_zero.le
      · exact gWith_order9720_simple_eq_zero.le
      · exact gWith_order9828_simple_le
      · exact gWith_order9900_simple_eq_zero.le
      · exact gWith_order10080_simple_eq_zero.le
      · exact gWith_order10208_simple_eq_zero.le
      · exact gWith_order10500_simple_eq_zero.le
      · exact gWith_order10584_simple_eq_zero.le
      · exact gWith_order10800_simple_eq_zero.le
      · exact gWith_order11100_simple_eq_zero.le
      · exact gWith_order11340_simple_le
      · exact gWith_order11520_simple_le
      · exact gWith_order11628_simple_eq_zero.le
      · exact gWith_order11700_simple_eq_zero.le
      · exact gWith_order12000_simple_le
      · exact gWith_order12240_simple_eq_zero.le
      · exact gWith_order12320_simple_eq_zero.le
      · exact gWith_order12432_simple_eq_zero.le
      · exact gWith_order12636_simple_eq_zero.le
      · exact gWith_order13500_simple_le
      · exact gWith_order13800_simple_le
      · exact gWith_order14080_simple_eq_zero.le
      · exact gWith_order14400_simple_eq_zero.le
      · exact gWith_order14700_simple_eq_zero.le
      · exact gWith_order14904_simple_eq_zero.le
      · exact Order15120.simple_le
      · exact gWith_order15288_simple_eq_zero.le
      · exact gWith_order15312_simple_eq_zero.le
      · exact gWith_order16200_simple_eq_zero.le
    _ = _ := by decide +kernel

/-- The exponent-fourteen comparison follows from the reduced count sums. -/
theorem finiteCumulative_fifteen_of_remaining_catalogue
    (hremaining :
      (∑ n ∈ remainingCatalogueNonsolvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) +
        (∑ n ∈ remainingCatalogueSimpleOrders, gWith (fun G => IsSimpleGroup G) n) ≤
          2196652970218828920661542375755857822) : FiniteCumulative 15 := by
  apply finiteCumulative_fifteen_of_final_catalogue
  let f (n : ℕ) := gWith (fun G => ¬ Group.IsSolvable G) n
  let gSimple (n : ℕ) := gWith (fun G => IsSimpleGroup G) n
  let N := finalNonsolvableOrders \ checkedNonsolvableOrders
  let S := finalSimpleOrders ∪ markedCatalogueRows
  have hsub : markedCatalogueRows ⊆ N := by decide +kernel
  have hdisjoint : Disjoint finalSimpleOrders markedCatalogueRows := by decide +kernel
  have hn := sum_inter_add_sum_sdiff finalNonsolvableOrders checkedNonsolvableOrders f
  have htransfer := sum_inter_add_sum_sdiff N markedCatalogueRows f
  rw [inter_eq_right.mpr hsub] at htransfer
  have hu := sum_union (f := gSimple) hdisjoint
  have hs := sum_inter_add_sum_sdiff S checkedSimpleOrders gSimple
  have hnBound := (sum_le_sum_of_subset (f := f)
    (inter_subset_right : finalNonsolvableOrders ∩ checkedNonsolvableOrders ⊆ checkedNonsolvableOrders)).trans
      checkedNonsolvableOrders_sum_le
  have hsBound := (sum_le_sum_of_subset (f := gSimple)
    (inter_subset_right : S ∩ checkedSimpleOrders ⊆ checkedSimpleOrders)).trans
      checkedSimpleOrders_sum_le
  have htransferBound := nonsolvable_marked_catalogue_sum_le markedCatalogueRows Subset.rfl
  change (∑ n ∈ remainingCatalogueNonsolvableOrders, f n) +
    (∑ n ∈ remainingCatalogueSimpleOrders, gSimple n) ≤ _ at hremaining
  change (∑ n ∈ finalNonsolvableOrders, f n) + (∑ n ∈ finalSimpleOrders, gSimple n) ≤ _
  change (∑ n ∈ finalNonsolvableOrders ∩ checkedNonsolvableOrders, f n) + (∑ n ∈ N, f n) = _ at hn
  change (∑ n ∈ markedCatalogueRows, f n) + (∑ n ∈ remainingCatalogueNonsolvableOrders, f n) = _ at htransfer
  change (∑ n ∈ S, gSimple n) =
    (∑ n ∈ finalSimpleOrders, gSimple n) + (∑ n ∈ markedCatalogueRows, gSimple n) at hu
  change (∑ n ∈ S ∩ checkedSimpleOrders, gSimple n) +
    (∑ n ∈ remainingCatalogueSimpleOrders, gSimple n) = _ at hs
  change (∑ n ∈ markedCatalogueRows, f n) ≤ (∑ n ∈ markedCatalogueRows, gSimple n) + _ at htransferBound
  omega

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_remaining_catalogue' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.finiteCumulative_fifteen_of_remaining_catalogue
