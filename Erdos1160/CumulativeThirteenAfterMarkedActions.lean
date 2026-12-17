module

public import Erdos1160.CumulativeThirteenAfterSylowRestrictions
public import Erdos1160.SeedThirteenMarkedSylowRows
public import Erdos1160.Order4200MarkedSylow
public import Erdos1160.SeedThirteenIndexFiveRows
public import Erdos1160.Order4680And6240RadicalFreeCount
import all Erdos1160.CumulativeThirteenAfterTransfer

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def markedActionOrders : Finset ℕ := {4200, 4680, 4800, 5400, 5600, 5880, 6240, 7056}

/-- The radical-free subtotal after the eight marked Sylow action counts. -/
def remainingRadicalFreeAfterMarkedActions : Finset ℕ :=
  remainingRadicalFreeAfterSylowRestrictions \ markedActionOrders

theorem card_remainingRadicalFreeAfterMarkedActions :
    remainingRadicalFreeAfterMarkedActions.card = 26 := by decide +kernel

private def markedActionCap : ℕ → ℕ
  | 4200 => 795745075740370408
  | 4680 => 319830986772877773839633
  | 4800 => 25141503019537458118688
  | 5400 => 63031189043861080512127048
  | 5600 => 795745067024793600
  | 5880 => 178175756714016216808
  | 6240 => 20575793482388469922471891
  | 7056 => 7409940437710431305970280
  | _ => 0

private theorem radical_free_le_markedActionCap {n : ℕ} (hn : n ∈ markedActionOrders) :
    gWith (fun G => solvableRadical G = ⊥) n ≤ markedActionCap n := by
  simp only [markedActionOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact radical_free_order4200_le
  · exact radical_free_order4680_le
  · exact radical_free_order4800_le
  · exact radical_free_order5400_le
  · exact radical_free_order5600_le
  · exact radical_free_order5880_le
  · exact radical_free_order6240_le
  · exact radical_free_order7056_le

private theorem sum_before_markedActions (R : Finset ℕ)
    (h : (∑ n ∈ R \ markedActionOrders, gWith (fun G => solvableRadical G = ⊥) n) ≤
      1252350849542735625789489933) :
    (∑ n ∈ R, gWith (fun G => solvableRadical G = ⊥) n) ≤ 1343712924763734879543398289 := by
  have hb := remove_bounded_orders R markedActionOrders _ markedActionCap
    (fun _ hn => radical_free_le_markedActionCap hn)
  have hcap : ∑ n ∈ markedActionOrders, markedActionCap n = 91362075220999253753908356 := by decide
  rw [hcap] at hb
  exact hb.trans ((Nat.add_le_add_right h _).trans_eq (by decide))

/-- Bound the exponent-thirteen residual sum by the remaining 26-order ledger. -/
theorem residual_sum_le_of_marked_actions
    (h : (∑ n ∈ remainingRadicalFreeAfterMarkedActions, gWith (fun G => solvableRadical G = ⊥) n) ≤
      1252350849542735625789489933) :
    (∑ n ∈ residual, g n) ≤ 9626303488418783419313522042 :=
  residual_sum_le_of_sylow_restrictions (sum_before_markedActions _ h)

theorem finiteCumulative_fourteen_of_marked_actions
    (h : (∑ n ∈ remainingRadicalFreeAfterMarkedActions, gWith (fun G => solvableRadical G = ⊥) n) ≤
      1252350849542735625789489933) : FiniteCumulative 14 :=
  finiteCumulative_fourteen_of_residual (residual_sum_le_of_marked_actions h)

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_marked_actions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_marked_actions
