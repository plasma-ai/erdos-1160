module

public import Erdos1160.SeedThirteenProperLiftRows0
public import Erdos1160.SeedThirteenProperLiftRows1
public import Erdos1160.SeedThirteenProperLiftRows2
public import Erdos1160.SeedThirteenProperLiftRows3
public import Erdos1160.SeedThirteenProperLiftRows4
public import Erdos1160.SeedThirteenProperLiftRows5
public import Erdos1160.SeedThirteenProperLiftRows6
public import Erdos1160.SeedThirteenProperLiftRows7
public import Erdos1160.SeedThirteenProperLiftRows8

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def properLiftOrders : Finset ℕ := [4200, 4212, 4320, 4400, 4500, 4536, 4620, 4680, 4800, 4896, 4928, 4960, 5040, 5148, 5292, 5400, 5460, 5472, 5600, 5616, 5760, 5880, 5940, 5952, 6000, 6048, 6072, 6240, 6300, 6336, 6480, 6600, 6720, 6804, 6840, 6864, 6888, 7000, 7056, 7200, 7296, 7488, 7560, 7644, 7800, 7920, 8064, 8100, 8160].toFinset

def properLiftCost : ℕ → ℕ
  | 4200 => 5995065336
  | 4212 => 15090334992
  | 4320 => 9229436099336287629312
  | 4400 => 0
  | 4500 => 18170918116500
  | 4536 => 99872702437802424768
  | 4620 => 848400
  | 4680 => 7538291911974304
  | 4800 => 86194306538774970368
  | 4896 => 1265027250798592
  | 4928 => 1484448071680
  | 4960 => 0
  | 5040 => 2887380817425617999248
  | 5148 => 155232
  | 5292 => 3555707786784
  | 5400 => 27212069542368672
  | 5460 => 37124127507504
  | 5472 => 0
  | 5600 => 2648398746463232
  | 5616 => 467655484416
  | 5760 => 6673718811726433386364928
  | 5880 => 2800531491768
  | 5940 => 31203411840
  | 5952 => 9361905470668800
  | 6000 => 151679740952144000
  | 6048 => 18117189915058752482304
  | 6072 => 0
  | 6240 => 4909923581630747200
  | 6300 => 27176786344640
  | 6336 => 0
  | 6480 => 104878910447920822837968
  | 6600 => 3163021490400
  | 6720 => 58999636195008386816
  | 6804 => 2940943431160930149436464
  | 6840 => 5690998949005696
  | 6864 => 1427306496
  | 6888 => 235200
  | 7000 => 71565316550000
  | 7056 => 3748529073287168
  | 7200 => 39434367941284864
  | 7296 => 0
  | 7488 => 0
  | 7560 => 9744983729957323282536
  | 7644 => 2843568
  | 7800 => 4454897769881328
  | 7920 => 5159643321552
  | 8064 => 17673688789301027791986304
  | 8100 => 3191075489289492
  | 8160 => 6434421858167865344
  | _ => 0

private theorem row_le {n : ℕ} (hn : n ∈ properLiftOrders) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤
      gWith (fun G => solvableRadical G = ⊥) n + properLiftCost n := by
  simp only [properLiftOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact proper_lifts_4200
  · exact proper_lifts_4212
  · exact proper_lifts_4320
  · exact proper_lifts_4400
  · exact proper_lifts_4500
  · exact proper_lifts_4536
  · exact proper_lifts_4620
  · exact proper_lifts_4680
  · exact proper_lifts_4800
  · exact proper_lifts_4896
  · exact proper_lifts_4928
  · exact proper_lifts_4960
  · exact proper_lifts_5040
  · exact proper_lifts_5148
  · exact proper_lifts_5292
  · exact proper_lifts_5400
  · exact proper_lifts_5460
  · exact proper_lifts_5472
  · exact proper_lifts_5600
  · exact proper_lifts_5616
  · exact proper_lifts_5760
  · exact proper_lifts_5880
  · exact proper_lifts_5940
  · exact proper_lifts_5952
  · exact proper_lifts_6000
  · exact proper_lifts_6048
  · exact proper_lifts_6072
  · exact proper_lifts_6240
  · exact proper_lifts_6300
  · exact proper_lifts_6336
  · exact proper_lifts_6480
  · exact proper_lifts_6600
  · exact proper_lifts_6720
  · exact proper_lifts_6804
  · exact proper_lifts_6840
  · exact proper_lifts_6864
  · exact proper_lifts_6888
  · exact proper_lifts_7000
  · exact proper_lifts_7056
  · exact proper_lifts_7200
  · exact proper_lifts_7296
  · exact proper_lifts_7488
  · exact proper_lifts_7560
  · exact proper_lifts_7644
  · exact proper_lifts_7800
  · exact proper_lifts_7920
  · exact proper_lifts_8064
  · exact proper_lifts_8100
  · exact proper_lifts_8160

/-- Every subset of the 49 rows has the same upper bound on contributions from proper radical quotients. -/
theorem nonsolvable_sum_le_radical_free_add_properLiftCost_of_subset
    (R : Finset ℕ) (hR : R ⊆ properLiftOrders) :
    ∑ n ∈ R, gWith (fun G => ¬ Group.IsSolvable G) n ≤
      (∑ n ∈ R, gWith (fun G => solvableRadical G = ⊥) n) + 27433465600584726489946016 := by
  have hc : ∑ n ∈ properLiftOrders, properLiftCost n = 27433465600584726489946016 := by decide +kernel
  have h := sum_le_sum fun n (hn : n ∈ R) => row_le (hR hn)
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_left ((sum_le_sum_of_subset hR).trans_eq hc) _)

end Erdos1160.SeedThirteen
