module

public import Erdos1160.CumulativeThirteenAfterRadicalFreeRows
public import Erdos1160.SeedThirteenSharedSylowRows
public import Erdos1160.Order4620ReciprocalNormalizer
public import Erdos1160.Order6888RadicalFreeCount
import all Erdos1160.CumulativeThirteenAfterTransfer

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def sylowRestrictedOrders : Finset ℕ := {4212, 4500, 4620, 5292, 6000, 6888, 7000, 7644}

/-- Remove the rows decided by the additional Sylow and simple-socle bounds. -/
def remainingRadicalFreeAfterSylowRestrictions : Finset ℕ := remainingRadicalFreeOrders \ sylowRestrictedOrders

theorem card_remainingRadicalFreeAfterSylowRestrictions :
    remainingRadicalFreeAfterSylowRestrictions.card = 34 := by decide +kernel

private def sylowRestrictedCap (n : ℕ) : ℕ :=
  if n = 6888 then 24961276182530800 else 0

private theorem radical_free_le_sylowRestrictedCap {n : ℕ} (hn : n ∈ sylowRestrictedOrders) :
    gWith (fun G => solvableRadical G = ⊥) n ≤ sylowRestrictedCap n := by
  simp only [sylowRestrictedOrders, mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact radical_free_order4212_eq_zero.le
  · exact radical_free_order4500_eq_zero.le
  · exact radical_free_order4620_eq_zero.le
  · exact radical_free_order5292_eq_zero.le
  · exact radical_free_order6000_eq_zero.le
  · exact radical_free_order6888_le
  · exact radical_free_order7000_eq_zero.le
  · exact radical_free_order7644_eq_zero.le

private theorem sum_before_sylowRestrictions (R : Finset ℕ)
    (h : (∑ n ∈ R \ sylowRestrictedOrders, gWith (fun G => solvableRadical G = ⊥) n) ≤
      1343712924763734879543398289) :
    (∑ n ∈ R, gWith (fun G => solvableRadical G = ⊥) n) ≤ 1343712924788696155725929089 := by
  have hsum := remove_bounded_orders R sylowRestrictedOrders _ sylowRestrictedCap
    (fun _ hn => radical_free_le_sylowRestrictedCap hn)
  have hcap : ∑ n ∈ sylowRestrictedOrders, sylowRestrictedCap n = 24961276182530800 := by decide
  rw [hcap] at hsum
  exact hsum.trans ((Nat.add_le_add_right h _).trans_eq (by decide))

/-- The exponent-thirteen residual sum from the remaining radical-free counts. -/
theorem residual_sum_le_of_sylow_restrictions
    (h : (∑ n ∈ remainingRadicalFreeAfterSylowRestrictions, gWith (fun G => solvableRadical G = ⊥) n) ≤
      1343712924763734879543398289) :
    (∑ n ∈ residual, g n) ≤ 9626303488418783419313522042 :=
  residual_sum_le_of_remaining_radical_free (sum_before_sylowRestrictions _ h)

theorem finiteCumulative_fourteen_of_sylow_restrictions
    (h : (∑ n ∈ remainingRadicalFreeAfterSylowRestrictions, gWith (fun G => solvableRadical G = ⊥) n) ≤
      1343712924763734879543398289) : FiniteCumulative 14 :=
  finiteCumulative_fourteen_of_residual (residual_sum_le_of_sylow_restrictions h)

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_sylow_restrictions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_sylow_restrictions
