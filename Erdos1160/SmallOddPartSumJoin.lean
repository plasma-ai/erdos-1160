module

public import Erdos1160.OddParts

import Erdos1160.DyadicPowers
import Erdos1160.FifteenTail
import Erdos1160.HigmanSimsFinite8192Endpoint
import Erdos1160.LargeNormalSolvableTail
import all Erdos1160.LargeOddPartAfterPrimeSquares
import Erdos1160.MixedOddThreeTotalBound
import Erdos1160.NormalSylowTwoNilpotentActionCover
import Erdos1160.OddPartTwentySevenCountBudget
import Erdos1160.OddPartTwentySevenResidualCount
import Erdos1160.OddTwentyOneEffectiveTail
import Erdos1160.PrimeOddPartAffine
import Erdos1160.PrimeSquareRemainderRemoval
import Erdos1160.Reduction
import Erdos1160.SmallPrimeTail
import Erdos1160.SolvableNineFifteenTail

/-!
# Cumulative comparison from the large odd-part sum

For odd parts from seventeen through thirty-one, first count the classes
with a normal solvable odd Hall subgroup or with a normal Sylow two-subgroup
and nilpotent complement. The residual count uses the prime case and the
three odd parts 21, 25 and 27.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem mixed_three_prefix_gap :
    higmanExponent (25017 + 1) + ((25017 ^ 2 + 2 * 25017 + 25 : ℕ) : ℝ) ≤
      higmanExponent 35740 := by
  norm_num [higmanExponent]

private theorem mixed_three_prefix_le {L : ℕ}
    (h : 128 * (∑ a ∈ range (L + 2),
      gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a)) ≤
      g (2 ^ 35740)) :
    128 * mixedFixedSquarePrefixCount (L + 1) ≤ g (2 ^ 35740) := by
  unfold mixedFixedSquarePrefixCount
  rw [show L + 1 + 1 = L + 2 by omega]
  exact h

private theorem mixed_three_prefix_35740 :
    128 * mixedFixedSquarePrefixCount (mixedFixedSquareTailCutoff 25018 9) ≤ g (2 ^ 35740) := by
  rw [show mixedFixedSquareTailCutoff 25018 9 = 25017 + 1 by decide]
  exact mixed_three_prefix_le (mixed_odd_three_prefix_le (L := 25017) (m := 35740) (A := 25)
    powerUpperBound_finite_6144_endpoint (by omega) (by omega) (by decide) mixed_three_prefix_gap)

private theorem oddPartThreeBound_from_35740 : OddPartThreeBound 35740 := by
  refine oddPartThreeBound_of_mixed_count powerUpperBound_finite_6144_endpoint
    (by omega) (by omega) (by decide)
    (three_pow_budget_mono (k₀ := 32) (by omega) (by decide)) ?_
  intro m hm
  exact (Nat.mul_le_mul_right _ (by decide : 32 ≤ 64)).trans
    (mixed_odd_three_bound_of_powerUpperBound_of_prefix powerUpperBound_finite_6144_endpoint
      (mixed_three_prefix_35740.trans (g_pow_mono hm)))

/-- Classes outside the two normal subgroup counts. -/
private def mediumResidual (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ HasNormalSolvable (oddPart n) G ∧ ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G

private theorem medium_residual_bound {m n : ℕ} (hm : 35740 ≤ m) (hn : 1 ≤ n) (hlt : n < 2 ^ m)
    (h17 : 17 ≤ oddPart n) (h33 : oddPart n < 33) :
    32 * 2 ^ m * gWith (mediumResidual n) n ≤ g (2 ^ m) := by
  have hpower := powerUpperBound_finite_6144_endpoint
  have hbudget : 8 * 32 * 9 ≤ 2 ^ m :=
    (by decide : 8 * 32 * 9 ≤ 2 ^ 12).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have htest : ∀ i : Fin 33, 17 ≤ i.val → Odd i.val →
      i.val.Prime ∨ i.val = 21 ∨ i.val = 25 ∨ i.val = 27 := by decide +kernel
  have ht : (oddPart n).Prime ∨ oddPart n = 21 ∨ oddPart n = 25 ∨ oddPart n = 27 :=
    htest ⟨oddPart n, h33⟩ h17 (odd_oddPart (by omega))
  rcases ht with hp | h21 | h25 | h27
  · by_cases heven : 2 ∣ n
    · exact mul_even_prime_residual_order_count_le hpower (by omega) (by omega) (by omega)
        hn hlt h17 ⟨hp, heven⟩
    have he := two_pow_mul_oddPart n
    rw [Nat.factorization_eq_zero_of_not_dvd heven, pow_zero, one_mul] at he
    have hz : classesWith (mediumResidual n) n = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨G, ⟨hG, hodd, _⟩, rfl⟩
      have hs : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime hp (by omega)
        (hG.trans (two_pow_mul_oddPart n).symm)
      exact hodd ⟨⊤, inferInstance, show Group.IsSolvable (⊤ : Subgroup G) from inferInstance,
        Subgroup.card_top.trans (hG.trans he.symm)⟩
    simp [gWith, hz]
  · have hc : gWith (mediumResidual n) n ≤ g n :=
      Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite n)
    have he : 2 ^ n.factorization 2 * 21 = n := h21 ▸ two_pow_mul_oddPart n
    apply (Nat.mul_le_mul_left _ hc).trans
    rw [← he]
    exact mul_odd_twenty_one_order_le hpower (by omega) (by omega) hbudget (he.symm ▸ hlt)
  · have he : 2 ^ n.factorization 2 * 25 = n := h25 ▸ two_pow_mul_oddPart n
    change oddPart n = 5 ^ 2 at h25
    have hc : gWith (mediumResidual n) n ≤ gWith (SolvablePrimeSquareResidual 5) n := by
      apply Set.ncard_le_ncard _ (classesWith_finite _ _)
      apply Set.image_mono
      rintro G ⟨hG, hodd, htwo⟩
      exact ⟨hG, isSolvable_of_prime_square_odd_part_order hG ⟨5, by decide, h25⟩,
        h25 ▸ hodd, h25 ▸ htwo⟩
    apply (Nat.mul_le_mul_left _ hc).trans
    rw [← he]
    exact mul_solvable_prime_square_order_count_le (p := 5) hpower (by omega) (by omega)
      (by omega) (by decide) le_rfl (he.symm ▸ hlt)
  · have he : 2 ^ n.factorization 2 * 27 = n := h27 ▸ two_pow_mul_oddPart n
    unfold mediumResidual
    simp only [h27]
    rw [← he]
    exact mul_odd_part_twenty_seven_order_le hpower (by omega) (by omega) (by omega)
      (he.symm ▸ hlt) (gWith_odd_part_twenty_seven_residual_le _)

private theorem medium_odd_parts_le {m : ℕ} (hm : 35740 ≤ m) :
    8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ oddPart n < 33, g n) ≤ g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter (fun n => 17 ≤ oddPart n ∧ oddPart n < 33)
  let T := (Ico 1 (2 ^ m)).filter (fun n => 17 ≤ oddPart n)
  have hsub : S ⊆ T := fun _ hn =>
    mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩
  have hcard : S.card ≤ 2 ^ m :=
    (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  let A (n : ℕ) := gWith (HasNormalSolvable (oddPart n)) n
  let B (n : ℕ) := gWith (HasNormalSylowTwoWithNilpotentComplement (oddPart n)) n
  let R (n : ℕ) := gWith (mediumResidual n) n
  have hpower := powerUpperBound_finite_6144_endpoint
  have hbudget : 32 * 9 ≤ 2 ^ m :=
    (by decide : 32 * 9 ≤ 2 ^ 9).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hA : 32 * ∑ n ∈ S, A n ≤ g (2 ^ m) :=
    (Nat.mul_le_mul_left 32 (sum_le_sum_of_subset hsub)).trans
      (mul_sum_large_normal_solvable_classes_le hpower (by omega) (by omega) hbudget)
  have hB : 32 * ∑ n ∈ S, B n ≤ g (2 ^ m) :=
    (Nat.mul_le_mul_left 32 (sum_le_sum_of_subset hsub)).trans
      (mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le hpower
        (by omega) (by omega) hbudget)
  have hR : 32 * ∑ n ∈ S, R n ≤ g (2 ^ m) := by
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
    calc
      _ = ∑ n ∈ S, 32 * 2 ^ m * R n := by rw [← mul_sum]; ring
      _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hi, h17, h33⟩ := mem_filter.mp hn
        exact medium_residual_bound hm (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 h17 h33
      _ = S.card * g (2 ^ m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hs : ∑ n ∈ S, g n ≤ (∑ n ∈ S, A n) + (∑ n ∈ S, B n) + ∑ n ∈ S, R n := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro n _
    rw [g_eq_normal_solvable_add_other (oddPart n) n, Nat.add_assoc]
    apply Nat.add_le_add_left
    have hc : classesWith (fun G => ¬ HasNormalSolvable (oddPart n) G) n ⊆
        classesWith (HasNormalSylowTwoWithNilpotentComplement (oddPart n)) n ∪
          classesWith (mediumResidual n) n := by
      rintro _ ⟨G, ⟨hG, hodd⟩, rfl⟩
      by_cases h : HasNormalSylowTwoWithNilpotentComplement (oddPart n) G
      · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
      · exact Or.inr ⟨G, ⟨hG, hodd, h⟩, rfl⟩
    exact (Set.ncard_le_ncard hc ((classesWith_finite _ _).union
      (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)
  change 8 * ∑ n ∈ S, g n ≤ g (2 ^ m)
  omega

/-- A bound on the sum at odd parts at least thirty-three suffices for
the strict cumulative comparison, also for a restricted count. -/
theorem sum_lt_of_large_odd_parts {f : ℕ → ℕ} {m : ℕ} (hm : 35740 ≤ m)
    (hf : ∀ n, f n ≤ g n)
    (hlarge : 8 * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n, f n) ≤ g (2 ^ m)) :
    ∑ n ∈ Ico 1 (2 ^ m), f n < g (2 ^ m) := by
  have hpower := powerUpperBound_finite_6144_endpoint
  have hrate (k : ℕ) (hk : 25018 ≤ k + 1) : 8 * 9 * (k + 1) < 2 ^ k := by
    have h := dyadic_power_rate_mono (C := 9) (K := 18) (m := k + 1)
      (by decide) (by omega) (by decide)
    rw [Nat.add_sub_cancel] at h
    exact (Nat.mul_le_mul_right _ (by decide : 8 * 9 ≤ 64 * 9)).trans_lt h
  have hpowers := (Nat.mul_le_mul_left 8 (sum_oddPart_one_le g m)).trans_lt
    (eight_mul_sum_powers_lt hpower hrate (by omega) (by omega))
  have hthree := oddPartThreeBound_from_35740 m hm
  have hsmall := smallPrimeOddPartBound_of_powerUpperBound hpower m
    ((by decide : smallPrimeTailCutoff 25018 9 ≤ 35740).trans hm)
  have hsolvable := solvableNineFifteenBound_of_powerUpperBound hpower m
    ((by decide : solvableNineFifteenKernelWeightCutoff 25018 9 25 ≤ 35740).trans hm)
  have hnonsolvable := nonsolvableNineFifteenBound_of_powerUpperBound hpower m
    ((by decide : max (25018 + 6) (max 132 (9 + 7)) ≤ 35740).trans hm)
  have hmedium := medium_odd_parts_le hm
  have hsum : ∑ n ∈ Ico 1 (2 ^ m), f n ≤
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 1, g n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, g n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ), g n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ),
        gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ),
        gWith (fun G => ¬ Group.IsSolvable G) n) +
      (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ oddPart n < 33, g n) +
      (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n, f n) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    by_cases h33 : 33 ≤ oddPart n
    · rw [ite_eq_left h33]
      exact Nat.le_add_left _ _
    rw [ite_eq_right h33, add_zero]
    refine (hf n).trans ?_
    by_cases h17 : 17 ≤ oddPart n
    · rw [ite_eq_left (And.intro h17 (lt_of_not_ge h33))]
      exact Nat.le_add_left _ _
    obtain ⟨c, hc⟩ := odd_oddPart (Nat.ne_of_gt (mem_Ico.mp hn).1)
    have hc7 : c ≤ 7 := by omega
    have hsplit := g_eq_solvable_add_nonsolvable n
    rw [hc]
    interval_cases c <;> simp [hsplit]
  omega

/-- From exponent 35740, a one-sixteenth bound on the sum at odd parts
at least thirty-three suffices for the strict cumulative comparison. -/
theorem erdos_1160_sum_lt_of_oddPart_ge_thirty_three {m : ℕ} (hm : 35740 ≤ m)
    (hlarge : 16 * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n, g n) ≤ g (2 ^ m)) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  sum_lt_of_large_odd_parts hm (fun _ => le_rfl)
    ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 16)).trans hlarge)

end Erdos1160

/-- info: 'Erdos1160.sum_lt_of_large_odd_parts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_lt_of_large_odd_parts

/-- info: 'Erdos1160.erdos_1160_sum_lt_of_oddPart_ge_thirty_three' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_lt_of_oddPart_ge_thirty_three
