module

public import Erdos1160.SeedFourteenProperCatalogueRows0
public import Erdos1160.SeedFourteenProperCatalogueRows1
public import Erdos1160.SeedFourteenProperCatalogueRows2
public import Erdos1160.SeedFourteenProperCatalogueRows3
public import Erdos1160.SeedFourteenProperCatalogueRows4
public import Erdos1160.SeedFourteenProperCatalogueRows5
public import Erdos1160.SeedFourteenProperCatalogueRows6

@[expose] public section

open Finset
namespace Erdos1160.SeedFourteen

def properCatalogueRows : Finset ℕ := [8424, 8580, 8800, 9000, 9408, 9504, 9520, 9720, 9828, 9900, 9920, 10208, 10500, 10584, 11016, 11100, 11340, 11448, 11628, 11700, 12000, 12144, 12180, 12240, 12320, 12432, 12636, 13500, 13776, 13800, 13944, 14080, 14560, 14700, 14880, 14904, 15200, 15288, 15312, 15400, 15876, 16020].toFinset

private def properCatalogueCharge : ℕ → ℕ
  | 8424 => 393570012624
  | 8580 => 27061900
  | 8800 => 0
  | 9000 => 103068560405360
  | 9408 => 3740518280405866432
  | 9504 => 0
  | 9520 => 0
  | 9720 => 7933914018903007792140904
  | 9828 => 7652887704
  | 9900 => 5629310816
  | 9920 => 6289290745587323223750
  | 10208 => 0
  | 10500 => 74950682365
  | 10584 => 776180170808956480
  | 11016 => 181133973412224
  | 11100 => 778804
  | 11340 => 5069852633276588307821056
  | 11448 => 0
  | 11628 => 0
  | 11700 => 56829656
  | 12000 => 27079343749485856
  | 12144 => 20871453452850
  | 12180 => 133924
  | 12240 => 19934074117021299
  | 12320 => 0
  | 12432 => 76975368
  | 12636 => 7516056397496160
  | 13500 => 3105032514064
  | 13776 => 1847134437584047368
  | 13800 => 30643240
  | 13944 => 238000
  | 14080 => 0
  | 14560 => 0
  | 14700 => 5926334965
  | 14880 => 7293006935974414838
  | 14904 => 0
  | 15200 => 0
  | 15288 => 616504801808
  | 15312 => 0
  | 15400 => 0
  | 15876 => 5239288555980918536097000
  | 16020 => 3268
  | _ => 0

private theorem properCatalogueRow_le {n : ℕ} (hn : n ∈ properCatalogueRows) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith (fun G => IsSimpleGroup G) n + properCatalogueCharge n := by
  simp only [properCatalogueRows,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nonsolvable_proper_catalogue_8424
  · exact nonsolvable_proper_catalogue_8580
  · exact nonsolvable_proper_catalogue_8800
  · exact nonsolvable_proper_catalogue_9000
  · exact nonsolvable_proper_catalogue_9408
  · exact nonsolvable_proper_catalogue_9504
  · exact nonsolvable_proper_catalogue_9520
  · exact nonsolvable_proper_catalogue_9720
  · exact nonsolvable_proper_catalogue_9828
  · exact nonsolvable_proper_catalogue_9900
  · exact nonsolvable_proper_catalogue_9920
  · exact nonsolvable_proper_catalogue_10208
  · exact nonsolvable_proper_catalogue_10500
  · exact nonsolvable_proper_catalogue_10584
  · exact nonsolvable_proper_catalogue_11016
  · exact nonsolvable_proper_catalogue_11100
  · exact nonsolvable_proper_catalogue_11340
  · exact nonsolvable_proper_catalogue_11448
  · exact nonsolvable_proper_catalogue_11628
  · exact nonsolvable_proper_catalogue_11700
  · exact nonsolvable_proper_catalogue_12000
  · exact nonsolvable_proper_catalogue_12144
  · exact nonsolvable_proper_catalogue_12180
  · exact nonsolvable_proper_catalogue_12240
  · exact nonsolvable_proper_catalogue_12320
  · exact nonsolvable_proper_catalogue_12432
  · exact nonsolvable_proper_catalogue_12636
  · exact nonsolvable_proper_catalogue_13500
  · exact nonsolvable_proper_catalogue_13776
  · exact nonsolvable_proper_catalogue_13800
  · exact nonsolvable_proper_catalogue_13944
  · exact nonsolvable_proper_catalogue_14080
  · exact nonsolvable_proper_catalogue_14560
  · exact nonsolvable_proper_catalogue_14700
  · exact nonsolvable_proper_catalogue_14880
  · exact nonsolvable_proper_catalogue_14904
  · exact nonsolvable_proper_catalogue_15200
  · exact nonsolvable_proper_catalogue_15288
  · exact nonsolvable_proper_catalogue_15312
  · exact nonsolvable_proper_catalogue_15400
  · exact nonsolvable_proper_catalogue_15876
  · exact nonsolvable_proper_catalogue_16020

theorem nonsolvable_proper_catalogue_sum_le (S : Finset ℕ) (hS : S ⊆ properCatalogueRows) :
    ∑ n ∈ S, gWith (fun G => ¬ Group.IsSolvable G) n ≤
      (∑ n ∈ S, gWith (fun G => IsSimpleGroup G) n) + 18249358210584684443050083 := by
  have hh := sum_le_sum (s := S) (fun _ hn => properCatalogueRow_le (hS hn))
  rw [sum_add_distrib] at hh
  have hc := sum_le_sum_of_subset (f := properCatalogueCharge) hS
  exact hh.trans (Nat.add_le_add_left (hc.trans_eq (by decide +kernel)) _)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_proper_catalogue_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_proper_catalogue_sum_le
