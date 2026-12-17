module

public import Erdos1160.CumulativeThirteenSolvableCoverage
public import Erdos1160.SeedThirteenEvenLedgerCoverage
public import Erdos1160.Order4960And6072Nonsolvable
public import Erdos1160.Order5376NonsolvableCount
public import Erdos1160.Order7680Nonsolvable
import all Erdos1160.CumulativeThirteenAfterTransfer

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def countedEvenNonsolvableOrders : Finset ℕ := {4960, 5376, 6072, 7680}

/-- The nonsolvable subtotal after the known row counts. -/
def remainingEvenNonsolvableLedger : Finset ℕ :=
  openEvenNonsolvableOrders \ countedEvenNonsolvableOrders

theorem card_remainingEvenNonsolvableLedger : remainingEvenNonsolvableLedger.card = 47 := by
  decide +kernel

private theorem sum_with_counted_orders (R : Finset ℕ)
    (h : (∑ n ∈ R \ countedEvenNonsolvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1371146390390706506233496369) :
    (∑ n ∈ R, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1380473413443391774611705419 := by
  let A := countedEvenNonsolvableOrders
  let F := fun n => gWith (fun G => ¬ Group.IsSolvable G) n
  let cap (n : ℕ) :=
    if n = 4960 then 191898783962510625 else
    if n = 5376 then 9325936474336556199444480 else
    if n = 6072 then 316234143225 else 1086386449611982110720
  have hsum := remove_bounded_orders R A F cap (by
    intro n hn
    have hn' : n = 4960 ∨ n = 5376 ∨ n = 6072 ∨ n = 7680 := by
      simpa only [A, countedEvenNonsolvableOrders, mem_insert, mem_singleton] using hn
    rcases hn' with rfl | rfl | rfl | rfl
    · simpa only [F, cap, ite_true] using gWith_order4960_nonsolvable_le
    · simpa only [F, cap, ite_eq_right (by decide : (5376 : ℕ) ≠ 4960), ite_true]
        using gWith_order5376_nonsolvable_le
    · simpa only [F, cap, ite_eq_right (by decide : (6072 : ℕ) ≠ 4960),
        ite_eq_right (by decide : (6072 : ℕ) ≠ 5376), ite_true] using gWith_order6072_nonsolvable_le
    · simpa only [F, cap, ite_eq_right (by decide : (7680 : ℕ) ≠ 4960), ite_eq_right (by decide : (7680 : ℕ) ≠ 5376),
        ite_eq_right (by decide : (7680 : ℕ) ≠ 6072)] using gWith_order7680_nonsolvable_le)
  have hcap : (∑ n ∈ A, cap n) = 9327023052685268378209050 := by decide
  rw [hcap] at hsum
  change (∑ n ∈ R \ A, F n) ≤ _ at h
  change (∑ n ∈ R, F n) ≤ _
  omega

private theorem count_before_incidence {R S : Finset ℕ} (hsub : R \ incidenceOrders ⊆ S)
    (hS : (∑ n ∈ S, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1380473413443391774611705419) :
    (∑ n ∈ R, gWith (fun G => ¬ Group.IsSolvable G) n) ≤ 1380473413443394407111524867 := by
  let F := fun n => gWith (fun G => ¬ Group.IsSolvable G) n
  have hb : (∑ n ∈ R \ incidenceOrders, F n) ≤ 1380473413443391774611705419 :=
    (sum_le_sum_of_subset hsub).trans hS
  have hc := nonsolvable_sum_le_after_incidenceOrders R
  change (∑ n ∈ R, F n) ≤ (∑ n ∈ R \ incidenceOrders, F n) + 2632499819448 at hc
  change (∑ n ∈ R, F n) ≤ _
  omega

/-- The strict cumulative comparison at exponent thirteen from the remaining
nonsolvable counts on the certified 47-order list. -/
theorem finiteCumulative_fourteen_of_nonsolvable_ledger
    (h : (∑ n ∈ remainingEvenNonsolvableLedger, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      1371146390390706506233496369) : FiniteCumulative 14 :=
  finiteCumulative_fourteen_of_nonsolvable_remainder
    (count_before_incidence remaining_even_nonsolvable_subset (sum_with_counted_orders _ h))

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_nonsolvable_ledger' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.finiteCumulative_fourteen_of_nonsolvable_ledger
