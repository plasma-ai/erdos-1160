module

public import Erdos1160.CumulativeThirteenRadicalFreeLedger
public import Erdos1160.SeedThirteenFullAffineCounts
public import Erdos1160.Order7296Solvable
public import Erdos1160.SeedThirteenPrimeDegreeRows
import all Erdos1160.CumulativeThirteenRadicalFreeLedger
import all Erdos1160.CumulativeThirteenAfterTransfer
import all Erdos1160.SeedThirteenPrimeSocleCost
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def countedRadicalFreeOrders : Finset ℕ := {4400, 4896, 5952, 6840, 7296}

/-- The remaining radical-free orders after the affine and prime-degree counts. -/
def remainingRadicalFreeOrders : Finset ℕ :=
  remainingEvenNonsolvableLedger \ countedRadicalFreeOrders

theorem card_remainingRadicalFreeOrders : remainingRadicalFreeOrders.card = 42 := by
  decide +kernel

private theorem radical_free_le_nonsolvable {n : ℕ} (hn : 1 < n) :
    gWith (fun G => solvableRadical G = ⊥) n ≤ gWith (fun G => ¬ Group.IsSolvable G) n :=
  Higman.gWith_le_of_order_cover fun _ hG hr => nonsolvable_of_radical_free (hG ▸ hn) hr

private def radicalFreeCap : ℕ → ℕ
  | 4896 => 17275368960
  | 5952 => 2857026816000
  | 6840 => 1422749715436304
  | _ => 0

private theorem radical_free_le_cap {n : ℕ} (hn : n ∈ countedRadicalFreeOrders) :
    gWith (fun G => solvableRadical G = ⊥) n ≤ radicalFreeCap n := by
  simp only [countedRadicalFreeOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact (radical_free_le_nonsolvable (by decide)).trans_eq gWith_order4400_nonsolvable_eq_zero
  · exact radical_free_order4896_le
  · exact radical_free_order5952_le
  · exact radical_free_order6840_le
  · exact (radical_free_le_nonsolvable (by decide)).trans_eq gWith_order7296_nonsolvable_eq_zero

private theorem sum_radical_free_le_after_counted (R : Finset ℕ)
    (h : (∑ n ∈ R \ countedRadicalFreeOrders, gWith (fun G => solvableRadical G = ⊥) n) ≤
      1343712924788696155725929089) :
    (∑ n ∈ R, gWith (fun G => solvableRadical G = ⊥) n) ≤ 1343712924790121779743550353 := by
  have hsum := remove_bounded_orders R countedRadicalFreeOrders (gWith (fun G => solvableRadical G = ⊥))
    radicalFreeCap fun _ hn => radical_free_le_cap hn
  have hcap : ∑ n ∈ countedRadicalFreeOrders, radicalFreeCap n = 1425624017621264 := by decide
  rw [hcap] at hsum
  exact hsum.trans ((Nat.add_le_add_right h _).trans_eq (by decide))

/-- The residual upper bound after the proper radical and five further order contributions. -/
theorem residual_sum_le_of_remaining_radical_free
    (h : (∑ n ∈ remainingRadicalFreeOrders, gWith (fun G => solvableRadical G = ⊥) n) ≤
      1343712924788696155725929089) :
    (∑ n ∈ residual, g n) ≤ 9626303488418783419313522042 :=
  residual_sum_le (nonsolvable_ledger_le_of_radical_free (sum_radical_free_le_after_counted _ h))

theorem finiteCumulative_fourteen_of_remaining_radical_free
    (h : (∑ n ∈ remainingRadicalFreeOrders, gWith (fun G => solvableRadical G = ⊥) n) ≤
      1343712924788696155725929089) : FiniteCumulative 14 :=
  finiteCumulative_fourteen_of_residual (residual_sum_le_of_remaining_radical_free h)

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_remaining_radical_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_remaining_radical_free
