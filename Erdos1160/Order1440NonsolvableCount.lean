module

public import Erdos1160.SolvableRadicalChiefFactorFiniteCount

import Erdos1160.FifteenRadicalFree
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order720Count
import Erdos1160.OrderNinety
import Erdos1160.OrderOneTwentySharp
import Erdos1160.OrderSixty
import Erdos1160.OrderThreeHundredSixtySharp
import all Erdos1160.OddExtensionFibers
import all Erdos1160.Order1260SolvableNormal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Nonsolvable groups of order 1440

The solvable radical quotient is of order 60, 120, 360, 720, or 1440.
The four proper divisors use existing bounds on all groups.
-/

@[expose] public section

open Equiv Finset Subgroup

namespace Erdos1160

private theorem order1440_terminal_order_of_radical_free (G : FiniteGrp.{0})
    (hG : Nat.card G ∣ 1440) (hNS : ¬ Group.IsSolvable G)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card G = 60 ∨ Nat.card G = 120 ∨ Nat.card G = 360 ∨ Nat.card G = 720 ∨
      Nat.card G = 1440 := by
  have hp : 2 < (Nat.card G).primeFactors.card :=
    lt_of_not_ge fun h => hNS (isSolvable_of_primeFactors_card_le_two G h)
  have hcases : ∀ d : Fin 1441, (d : ℕ) ∣ 1440 → 2 < (d : ℕ).primeFactors.card →
      (∃ a : Fin 6, (d : ℕ) = 2 ^ a.val * 15) ∨ (d : ℕ) = 90 ∨ (d : ℕ) = 180 ∨
        (d : ℕ) = 360 ∨ (d : ℕ) = 720 ∨ (d : ℕ) = 1440 := by decide +kernel
  have hc : (∃ a : Fin 6, Nat.card G = 2 ^ a.val * 15) ∨ Nat.card G = 90 ∨
      Nat.card G = 180 ∨ Nat.card G = 360 ∨ Nat.card G = 720 ∨ Nat.card G = 1440 :=
    hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hG)⟩ hG hp
  rcases hc with ⟨a, ha⟩ | h90 | h180 | h360 | h720 | h1440
  · rcases nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen
      ha hNS hrad with h | h
    · obtain ⟨e⟩ := h
      left
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
      decide
    · obtain ⟨e⟩ := h
      right
      left
      rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
      decide
  · obtain ⟨P, hPN, hP⟩ := exists_normal_five_of_card_ninety h90
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let : IsCyclic P := isCyclic_of_prime_card hP
    have hb := hrad P hPN (inferInstance : Group.IsSolvable P)
    have hc := (Subgroup.eq_bot_iff_card P).mp hb
    rw [hP] at hc
    exact ((by decide : 5 ≠ 1) hc).elim
  · have htop : Nat.card (⊤ : Subgroup G) = 180 := Subgroup.card_top.trans h180
    obtain ⟨N, hN, hNb, hNSolv⟩ :=
      exists_nontrivial_solvable_normal_of_normal_180 G ⊤ htop
    exact (hNb (hrad N hN hNSolv)).elim
  · exact Or.inr (Or.inr (Or.inl h360))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h720)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h1440)))

/-- Only five radical quotient orders can occur for nonsolvable groups of order 1440. -/
theorem order1440_radical_quotient_cover (E : FiniteGrp.{0}) (hE : Nat.card E = 1440)
    (hNS : ¬ Group.IsSolvable E) :
    HasSolvableRadicalQuotientOrder 60 E ∨ HasSolvableRadicalQuotientOrder 120 E ∨
      HasSolvableRadicalQuotientOrder 360 E ∨ HasSolvableRadicalQuotientOrder 720 E ∨
      HasSolvableRadicalQuotientOrder 1440 E := by
  let R := solvableRadical E
  let G := FiniteGrp.of (E ⧸ R)
  have hd : Nat.card G ∣ 1440 := hE ▸ R.index_eq_card ▸ R.index_dvd_card
  have hqNS : ¬ Group.IsSolvable G := by
    intro h
    let : Group.IsSolvable (E ⧸ R) := h
    exact hNS (Group.isSolvable_of_subgroup_quotient R)
  exact order1440_terminal_order_of_radical_free G hd hqNS
    (quotient_solvableRadical_no_solvable_normal_subgroup E)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order1440LiftMultiplier_values :
    refinedRadicalChiefLiftMultiplier 60 5 1440 = 1608376320 ∧
    refinedRadicalChiefLiftMultiplier 120 5 1440 = 93585408 ∧
    refinedRadicalChiefLiftMultiplier 360 5 1440 = 1540096 ∧
    refinedRadicalChiefLiftMultiplier 720 5 1440 = 1024 := by
  decide +kernel

/-- A bound on the radical-free family completes the nonsolvable count at order 1440. -/
theorem gWith_nonsolvable_order1440_le_of_radical_free_bound
    (hR : gWith (fun E => solvableRadical E = ⊥) 1440 ≤ 78422400) :
    gWith (fun E => ¬ Group.IsSolvable E) 1440 ≤ 1297294411136 := by
  let P (i : Fin 5) : FiniteGrp.{0} → Prop :=
    ![HasSolvableRadicalQuotientOrder 60, HasSolvableRadicalQuotientOrder 120,
      HasSolvableRadicalQuotientOrder 360, HasSolvableRadicalQuotientOrder 720,
      HasSolvableRadicalQuotientOrder 1440] i
  have h := gWith_le_sum_of_cover (fun E => ¬ Group.IsSolvable E) P 1440 (by
    intro E hE hnsolv
    rcases order1440_radical_quotient_cover E hE hnsolv with h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩)
  rw [Fin.sum_univ_five] at h
  change gWith (fun E => ¬ Group.IsSolvable E) 1440 ≤
    gWith (HasSolvableRadicalQuotientOrder 60) 1440 +
    gWith (HasSolvableRadicalQuotientOrder 120) 1440 +
    gWith (HasSolvableRadicalQuotientOrder 360) 1440 +
    gWith (HasSolvableRadicalQuotientOrder 720) 1440 +
    gWith (HasSolvableRadicalQuotientOrder 1440) 1440 at h
  rw [gWith_radical_quotient_order_self] at h
  have h₁ := gWith_radical_quotient_le_of_refined_terminal_cap 60 5 1440 29 1608376320
    (by decide) g_sixty_le_twenty_nine (by decide) order1440LiftMultiplier_values.1
  have h₂ := gWith_radical_quotient_le_of_refined_terminal_cap 120 5 1440 48 93585408
    (by decide) g_one_hundred_twenty_le_forty_eight (by decide) order1440LiftMultiplier_values.2.1
  have h₃ := gWith_radical_quotient_le_of_refined_terminal_cap 360 5 1440 285194 1540096
    (by decide) g_three_hundred_sixty_le_285194 (by decide) order1440LiftMultiplier_values.2.2.1
  have h₄ := gWith_radical_quotient_le_of_refined_terminal_cap 720 5 1440 787944177 1024
    (by decide) g_order720_le (by decide) order1440LiftMultiplier_values.2.2.2
  exact h.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) h₄) hR)

end Erdos1160

/--
info: 'Erdos1160.gWith_nonsolvable_order1440_le_of_radical_free_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_order1440_le_of_radical_free_bound
