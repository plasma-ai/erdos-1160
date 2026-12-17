module

public import Erdos1160.SeedFourteenCrossSylowRows
public import Erdos1160.Order13572Involutions
public import Erdos1160.SeedFourteenPrimeSquareLocalRows
public import Erdos1160.Order12348SylowOrbits

public section

open Finset

namespace Erdos1160.SeedFourteen

@[expose] def crossSylowOrders : Finset ℕ := {8820, 8960, 9660, 9800, 9856, 10692, 12012, 12348, 13520, 13552, 13572, 14160, 15680}

private def crossSylowCap : ℕ → ℕ
  | 8820 => 27521280
  | 9660 => 108000
  | 12012 => 406224
  | 14160 => 14753280
  | _ => 0

theorem crossSylowOrders_sum_le :
    (∑ n ∈ crossSylowOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 42788784 := by
  calc
    _ ≤ ∑ n ∈ crossSylowOrders, crossSylowCap n := by
      apply sum_le_sum
      intro n hn
      simp only [crossSylowOrders, mem_insert, mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact nonsolvable_le_8820
      · exact nonsolvable_zero_8960.le
      · exact nonsolvable_le_9660
      · exact nonsolvable_zero_9800.le
      · exact nonsolvable_zero_9856.le
      · exact nonsolvable_zero_10692.le
      · exact nonsolvable_le_12012
      · exact nonsolvable_zero_12348.le
      · exact nonsolvable_zero_13520.le
      · exact nonsolvable_zero_13552.le
      · exact nonsolvable_zero_13572.le
      · exact nonsolvable_le_14160
      · exact nonsolvable_zero_15680.le
    _ = _ := by decide

theorem nonsolvable_sum_le_sdiff_crossSylowOrders (s : Finset ℕ) :
    (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      (∑ n ∈ s \ crossSylowOrders, gWith (fun G => ¬ Group.IsSolvable G) n) + 42788784 := by
  have he := sum_inter_add_sum_sdiff s crossSylowOrders (gWith (fun G => ¬ Group.IsSolvable G))
  have hi := (sum_le_sum_of_subset (f := gWith (fun G => ¬ Group.IsSolvable G))
    (inter_subset_right : s ∩ crossSylowOrders ⊆ crossSylowOrders)).trans crossSylowOrders_sum_le
  omega

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_sum_le_sdiff_crossSylowOrders' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_sum_le_sdiff_crossSylowOrders
