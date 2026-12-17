module

public import Erdos1160.SolvableRadicalChiefFactorFiniteCount

import all Erdos1160.OddExtensionFibers
import Erdos1160.Order2016RadicalQuotient
import Erdos1160.OrderFiveHundredFourNormalizerCosetBound
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderOneThousandEight
import Erdos1160.OrderThreeHundredThirtySix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Nonsolvable groups of order 2016

Chief factors inside the solvable radical preserve its quotient order.
The four terminal orders give the required subtotal.
-/

@[expose] public section

open Finset

namespace Erdos1160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order2016LiftMultiplier_values :
    refinedRadicalChiefLiftMultiplier 168 4 2016 = 126615552 ∧
    refinedRadicalChiefLiftMultiplier 336 4 2016 = 147456 ∧
    refinedRadicalChiefLiftMultiplier 504 4 2016 = 2129920 ∧
    refinedRadicalChiefLiftMultiplier 1008 4 2016 = 1024 := by
  decide +kernel

/-- The four terminal orders give an upper bound for the nonsolvable classes of order 2016. -/
theorem gWith_order2016_nonsolvable_le_of_terminal_cover
    (hcover : ∀ E : FiniteGrp.{0}, Nat.card E = 2016 → ¬ Group.IsSolvable E →
      HasSolvableRadicalQuotientOrder 168 E ∨ HasSolvableRadicalQuotientOrder 336 E ∨
        HasSolvableRadicalQuotientOrder 504 E ∨ HasSolvableRadicalQuotientOrder 1008 E) :
    gWith (fun E => ¬ Group.IsSolvable E) 2016 ≤ 2514758205440 := by
  let P (i : Fin 4) : FiniteGrp.{0} → Prop :=
    ![HasSolvableRadicalQuotientOrder 168, HasSolvableRadicalQuotientOrder 336,
      HasSolvableRadicalQuotientOrder 504, HasSolvableRadicalQuotientOrder 1008] i
  have h := gWith_le_sum_of_cover (fun E => ¬ Group.IsSolvable E) P 2016 (by
    intro E hE hnsolv
    rcases hcover E hE hnsolv with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩)
  rw [Fin.sum_univ_four] at h
  change gWith (fun E => ¬ Group.IsSolvable E) 2016 ≤
    gWith (HasSolvableRadicalQuotientOrder 168) 2016 +
    gWith (HasSolvableRadicalQuotientOrder 336) 2016 +
    gWith (HasSolvableRadicalQuotientOrder 504) 2016 +
    gWith (HasSolvableRadicalQuotientOrder 1008) 2016 at h
  have h₁ : gWith (HasSolvableRadicalQuotientOrder 168) 2016 ≤ 177261772800 :=
    gWith_radical_quotient_le_of_refined_terminal_cap 168 4 2016 1400 126615552 (by decide)
      g_one_hundred_sixty_eight_le_1400 (by decide) order2016LiftMultiplier_values.1
  have h₂ : gWith (HasSolvableRadicalQuotientOrder 336) 2016 ≤ 13840809984 :=
    gWith_radical_quotient_le_of_refined_terminal_cap 336 4 2016 93864 147456 (by decide)
      g_three_hundred_thirty_six_le_93864 (by decide) order2016LiftMultiplier_values.2.1
  have h₃ : gWith (HasSolvableRadicalQuotientOrder 504) 2016 ≤ 1861294489600 :=
    gWith_radical_quotient_le_of_refined_terminal_cap 504 4 2016 873880 2129920 (by decide)
      g_five_hundred_four_le_873880 (by decide) order2016LiftMultiplier_values.2.2.1
  have h₄ : gWith (HasSolvableRadicalQuotientOrder 1008) 2016 ≤ 462361133056 :=
    gWith_radical_quotient_le_of_refined_terminal_cap 1008 4 2016 451524544 1024 (by decide)
      g_one_thousand_eight_le (by decide) order2016LiftMultiplier_values.2.2.2
  exact h.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) h₄)

/-- The nonsolvable groups of order 2016 have at most 2514758205440 classes. -/
theorem gWith_order2016_nonsolvable_le :
    gWith (fun E => ¬ Group.IsSolvable E) 2016 ≤ 2514758205440 :=
  gWith_order2016_nonsolvable_le_of_terminal_cover order2016_radical_quotient_cover

end Erdos1160

/--
info: 'Erdos1160.gWith_order2016_nonsolvable_le_of_terminal_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order2016_nonsolvable_le_of_terminal_cover

/--
info: 'Erdos1160.gWith_order2016_nonsolvable_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order2016_nonsolvable_le
