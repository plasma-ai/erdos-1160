module

public import Erdos1160.SeedFourteenLargerSimpleFactorRows
import Erdos1160.Order11520NonsolvableCount

public section

open Finset
namespace Erdos1160.SeedFourteen

@[expose] def markedCatalogueRows : Finset ℕ := [9600, 10080, 10800, 11520, 14400, 15120, 16200].toFinset

private def markedRowCharge : ℕ → ℕ
  | 9600 => 14534231561478086130351635738688
  | 10080 => 325500362385942085913996992222189
  | 10800 => 45949739384615572891498137473473417
  | 11520 => 20046327109082187190342786394148097
  | 14400 => 47065722353030281738691137064251
  | 15120 => 41465611819702640168056839581539357
  | 16200 => 64355164729388284241634513181937776
  | _ => 0

private theorem marked_row_le {n : ℕ} (hn : n ∈ markedCatalogueRows) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith (fun G => IsSimpleGroup G) n + markedRowCharge n := by
  simp only [markedCatalogueRows,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact nonsolvable_larger_socle_catalogue_9600
  · exact nonsolvable_two_socle_catalogue_10080
  · exact nonsolvable_two_socle_catalogue_10800
  · exact gWith_order11520_nonsolvable_le.trans (Nat.add_le_add_right
      (Higman.gWith_le_of_order_cover fun _ _ h => h.1) _)
  · exact nonsolvable_two_socle_catalogue_14400
  · exact nonsolvable_larger_socle_catalogue_15120
  · exact nonsolvable_larger_socle_catalogue_16200

theorem nonsolvable_marked_catalogue_sum_le (S : Finset ℕ) (hS : S ⊆ markedCatalogueRows) :
    ∑ n ∈ S, gWith (fun G => ¬ Group.IsSolvable G) n ≤
      (∑ n ∈ S, gWith (fun G => IsSimpleGroup G) n) + 172203943359089134945315316396123775 := by
  have h := sum_le_sum (s := S) (fun _ hn => marked_row_le (hS hn))
  rw [sum_add_distrib] at h
  exact h.trans (Nat.add_le_add_left ((sum_le_sum_of_subset (f := markedRowCharge) hS).trans_eq (by decide +kernel)) _)

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_marked_catalogue_sum_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_marked_catalogue_sum_le
