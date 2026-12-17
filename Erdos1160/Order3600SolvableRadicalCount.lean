module

public import Erdos1160.Definitions
public import Erdos1160.SolvableRadical

import Erdos1160.Order1800Count
import Erdos1160.Order720Count
import Erdos1160.OrderFourHundredFifty
import Erdos1160.OrderFourHundredSharp
import Erdos1160.OrderNineHundred
import Erdos1160.OrderOneHundredFortyFourSharp
import Erdos1160.OrderTwelveHundred
import Erdos1160.PrimeSquareSylowSplitCount
import Erdos1160.SolvableChiefFactor
import Erdos1160.SolvableChiefFactorRecurrence

/-!
# Groups of order 3600 with nontrivial solvable radical
-/

public section

open Finset

namespace Erdos1160

private def order3600QuotientCap : ℕ → ℕ
  | 2 => 513352800
  | 3 => 63420074160
  | 4 => 2842500
  | 5 => 787944177
  | 8 => 43200
  | 9 => 124160
  | 16 => 36
  | 25 => 3112
  | _ => 0

private def order3600ChiefCost (d : ℕ) : ℕ :=
  let q := 3600 / d
  q * d ^ (q.factorization d.minFac + 1).choose 2

set_option maxRecDepth 8192 in
private theorem order3600_chief_orders :
    (3600 : ℕ).divisors.filter IsPrimePow = {2, 3, 4, 5, 8, 9, 16, 25} := by decide +kernel

set_option maxRecDepth 8192 in
private theorem order3600_weighted_cap :
    (∑ d ∈ (3600 : ℕ).divisors.filter IsPrimePow, order3600QuotientCap d * order3600ChiefCost d) ≤
      290451042213428 := by
  rw [order3600_chief_orders]
  decide +kernel

/-- Counting a single elementary abelian chief kernel suffices at order 3600. -/
theorem gWith_order3600_nontrivial_solvable_radical_le :
    gWith (fun G => solvableRadical G ≠ ⊥) 3600 ≤ 290451042213428 := by
  classical
  let A : FiniteGrp.{0} → Prop := fun _ => True
  have h := gWith_le_sum_elementary_chief_factors_of_cover (fun G => solvableRadical G ≠ ⊥) A
    3600 (by decide) (by
      intro E _ hR
      obtain ⟨N, p, r, hN, _, _, hmin, hp, hr, hcard, he⟩ :=
        exists_minimal_normal_elementary_abelian (solvableRadical E) hR
      exact ⟨N, p, r, hN, hp, hr, hcard, he, hmin, trivial⟩)
  have hall (q : ℕ) : gWith A q = g q := by simp [A, gWith, g]
  have hcap (d : ℕ) (hd : d ∈ (3600 : ℕ).divisors.filter IsPrimePow) :
      gWith A (3600 / d) ≤ order3600QuotientCap d := by
    rw [hall]
    rw [order3600_chief_orders] at hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show 3600 / 2 = 1800 by decide, show order3600QuotientCap 2 = 513352800 by decide]
      exact g_one_thousand_eight_hundred_le
    · rw [show 3600 / 3 = 1200 by decide, show order3600QuotientCap 3 = 63420074160 by decide]
      exact g_twelve_hundred_le
    · rw [show 3600 / 4 = 900 by decide, show order3600QuotientCap 4 = 2842500 by decide]
      exact g_nine_hundred_le
    · rw [show 3600 / 5 = 720 by decide, show order3600QuotientCap 5 = 787944177 by decide]
      exact g_order720_le
    · rw [show 3600 / 8 = 450 by decide, show order3600QuotientCap 8 = 43200 by decide]
      exact g_four_hundred_fifty_le
    · rw [show 3600 / 9 = 400 by decide, show order3600QuotientCap 9 = 124160 by decide]
      exact g_four_hundred_le_124160
    · rw [show 3600 / 16 = 225 by decide, show order3600QuotientCap 16 = 36 by decide]
      exact g_two_hundred_twenty_five_le
    · rw [show 3600 / 25 = 144 by decide, show order3600QuotientCap 25 = 3112 by decide]
      exact g_one_hundred_forty_four_le_3112
  change gWith (fun G => solvableRadical G ≠ ⊥) 3600 ≤
    ∑ d ∈ (3600 : ℕ).divisors.filter IsPrimePow, gWith A (3600 / d) * order3600ChiefCost d at h
  refine h.trans ((sum_le_sum fun d hd => Nat.mul_le_mul_right (order3600ChiefCost d) (hcap d hd)).trans ?_)
  exact order3600_weighted_cap

end Erdos1160
