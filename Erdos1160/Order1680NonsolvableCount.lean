module

public import Erdos1160.SolvableRadicalChiefFactorFiniteCount

import Erdos1160.FifteenRadicalFree
import all Erdos1160.OddExtensionFibers
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.OrderThreeHundredThirtySix
import all Erdos1160.SolvableChiefFactorRecurrence
import Mathlib.Data.Fin.VecNotation

/-!
# An upper bound for nonsolvable classes at order 1680

Count lifts from the four possible orders of a nontrivial radical quotient.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem order1680_radical_free_five_models (G : FiniteGrp.{0}) {a : ℕ}
    (hG : Nat.card G = 2 ^ a * 15) (hcard : 1 < Nat.card G)
    (hR : solvableRadical G = ⊥) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) ∨ Nonempty (G ≃* Perm (Fin 5)) := by
  have hrad (N : Subgroup G) (hN : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
    let : N.Normal := hN
    let : Group.IsSolvable N := hs
    exact le_antisymm ((le_solvableRadical N).trans_eq hR) bot_le
  have hn : ¬ Group.IsSolvable G := by
    intro hs
    let : Group.IsSolvable G := hs
    let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hcard
    exact top_ne_bot (hrad ⊤ inferInstance inferInstance)
  exact nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen hG hn hrad

private theorem gWith_order_sixty_radical_free_le_one :
    gWith (fun G => solvableRadical G = ⊥) 60 ≤ 1 := by
  let K := FiniteGrp.of (alternatingGroup (Fin 5))
  have hcover : classesWith (fun G => solvableRadical G = ⊥) 60 ⊆ {cls K} := by
    rintro _ ⟨G, ⟨hG, hR⟩, rfl⟩
    rcases order1680_radical_free_five_models G (a := 2) hG (by rw [hG]; decide) hR with
      h | e
    · exact Set.mem_singleton_iff.mpr ((cls_eq_iff G K).mpr h)
    · have hS : Nat.card (Perm (Fin 5)) = 120 := by rw [Nat.card_perm, Nat.card_fin]; decide
      have h := Nat.card_congr (Classical.choice e).toEquiv
      rw [hG, hS] at h
      contradiction
  exact (Set.ncard_le_ncard hcover (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

private theorem gWith_order_one_hundred_twenty_radical_free_le_one :
    gWith (fun G => solvableRadical G = ⊥) 120 ≤ 1 := by
  let K := FiniteGrp.of (Perm (Fin 5))
  have hcover : classesWith (fun G => solvableRadical G = ⊥) 120 ⊆ {cls K} := by
    rintro _ ⟨G, ⟨hG, hR⟩, rfl⟩
    rcases order1680_radical_free_five_models G (a := 3) hG (by rw [hG]; decide) hR with
      e | h
    · have hA : Nat.card (alternatingGroup (Fin 5)) = 60 := by
        rw [nat_card_alternatingGroup, Nat.card_fin]
        decide
      have h := Nat.card_congr (Classical.choice e).toEquiv
      rw [hG, hA] at h
      contradiction
    · exact Set.mem_singleton_iff.mpr ((cls_eq_iff G K).mpr h)
  exact (Set.ncard_le_ncard hcover (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

private theorem order1680_radical_free_count_le (d : ℕ) :
    gWith (fun G => solvableRadical G = ⊥) d ≤ g d :=
  Set.ncard_le_ncard (Set.image_mono fun _ hG => hG.1) (classes_finite d)

private theorem gWith_order1680_nonsolvable_le_radical_quotient_counts
    (hrad : ∀ Q : FiniteGrp.{0}, Nat.card Q ∣ 1680 → 1 < Nat.card Q →
      solvableRadical Q = ⊥ → Nat.card Q ∈ ({60, 120, 168, 336} : Finset ℕ)) :
    gWith (fun G => ¬ Group.IsSolvable G) 1680 ≤
      gWith (HasSolvableRadicalQuotientOrder 60) 1680 +
        gWith (HasSolvableRadicalQuotientOrder 120) 1680 +
        gWith (HasSolvableRadicalQuotientOrder 168) 1680 +
        gWith (HasSolvableRadicalQuotientOrder 336) 1680 := by
  let F : Fin 4 → FiniteGrp.{0} → Prop := ![HasSolvableRadicalQuotientOrder 60,
    HasSolvableRadicalQuotientOrder 120, HasSolvableRadicalQuotientOrder 168,
    HasSolvableRadicalQuotientOrder 336]
  have h := gWith_le_sum_of_cover (fun G => ¬ Group.IsSolvable G) F 1680 (by
    intro G hG hnon
    let R := solvableRadical G
    have hdiv : Nat.card (G ⧸ R) ∣ 1680 := hG ▸ R.index_eq_card ▸ R.index_dvd_card
    have hcard : 1 < Nat.card (G ⧸ R) := by
      by_contra! h
      let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp h
      exact hnon (Group.isSolvable_of_subgroup_quotient R)
    have hbot : solvableRadical (G ⧸ R) = ⊥ :=
      quotient_solvableRadical_no_solvable_normal_subgroup G _ inferInstance inferInstance
    have hd := hrad (FiniteGrp.of (G ⧸ R)) hdiv hcard hbot
    change Nat.card (G ⧸ R) ∈ ({60, 120, 168, 336} : Finset ℕ) at hd
    have hcases : Nat.card (G ⧸ R) = 60 ∨ Nat.card (G ⧸ R) = 120 ∨
        Nat.card (G ⧸ R) = 168 ∨ Nat.card (G ⧸ R) = 336 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
    rcases hcases with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
  simpa [F, add_assoc] using h

private theorem gWith_order1680_radical_quotient_le_of_terminal_cap (d B M : ℕ)
    (hB : gWith (fun G => solvableRadical G = ⊥) d ≤ B) (hd : 1680 ≤ 2 ^ 5 * d)
    (hM : radicalChiefLiftMultiplier (fun _ q => q) d 5 1680 = M) :
    gWith (HasSolvableRadicalQuotientOrder d) 1680 ≤ B * M := by
  have h := gWith_radical_quotient_le_chief_lift_multiplier (fun _ q => q) d 5 1680
    (defaultChiefFactorQuotientBounds _) (by decide) hd
  rw [hM, gWith_radical_quotient_order_self] at h
  exact h.trans (Nat.mul_le_mul_right _ hB)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order1680_radical_lift_multipliers :
    radicalChiefLiftMultiplier (fun _ q => q) 60 5 1680 = 14821862400 ∧
      radicalChiefLiftMultiplier (fun _ q => q) 120 5 1680 = 8294400 ∧
      radicalChiefLiftMultiplier (fun _ q => q) 168 5 1680 = 12644352 ∧
      radicalChiefLiftMultiplier (fun _ q => q) 336 5 1680 = 336 := by
  decide +kernel

/-- The nonsolvable count at order 1680 is at most 32563787904 if the
nontrivial radical quotients have orders 60, 120, 168, or 336. -/
theorem gWith_nonsolvable_order1680_le_of_terminal
    (hrad : ∀ Q : FiniteGrp.{0}, Nat.card Q ∣ 1680 → 1 < Nat.card Q →
      solvableRadical Q = ⊥ → Nat.card Q ∈ ({60, 120, 168, 336} : Finset ℕ)) :
    gWith (fun G => ¬ Group.IsSolvable G) 1680 ≤ 32563787904 := by
  have h₁ := gWith_order1680_radical_quotient_le_of_terminal_cap 60 1 14821862400
    gWith_order_sixty_radical_free_le_one (by decide) order1680_radical_lift_multipliers.1
  have h₂ := gWith_order1680_radical_quotient_le_of_terminal_cap 120 1 8294400
    gWith_order_one_hundred_twenty_radical_free_le_one (by decide)
    order1680_radical_lift_multipliers.2.1
  have h₃ := gWith_order1680_radical_quotient_le_of_terminal_cap 168 1400 12644352
    ((order1680_radical_free_count_le 168).trans g_one_hundred_sixty_eight_le_1400)
    (by decide) order1680_radical_lift_multipliers.2.2.1
  have h₄ := gWith_order1680_radical_quotient_le_of_terminal_cap 336 93864 336
    ((order1680_radical_free_count_le 336).trans g_three_hundred_thirty_six_le_93864)
    (by decide) order1680_radical_lift_multipliers.2.2.2
  exact (gWith_order1680_nonsolvable_le_radical_quotient_counts hrad).trans
    ((Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) h₄).trans_eq (by decide +kernel))

end Erdos1160

/--
info: 'Erdos1160.gWith_nonsolvable_order1680_le_of_terminal' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_order1680_le_of_terminal
