module

public import Erdos1160.BinaryLightChiefFactorTail
public import Erdos1160.BoundedPermutationChiefFactorCount
public import Erdos1160.SolvableRadicalChiefFactorEnvelope

/-!
# Groups whose radical quotient has an admissible permutation action
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The chief-factor envelope at the terminal order bounds each possible
radical quotient, giving an ambient-order factor for the divisor sum. -/
theorem gWith_small_permutation_radical_quotient_le_mul_chiefFactorEnvelope
    (n : ℕ) (hn : 0 < n) :
    gWith (HasSolvableRadicalQuotientIn HasSmallFaithfulPermutationAction) n ≤
      n * chiefFactorEnvelope n := by
  have hroot (d : ℕ) (hd : d ∈ n.divisors) :
      gWith (fun E => solvableRadical E = ⊥ ∧ HasSmallFaithfulPermutationAction E) d ≤
        chiefFactorEnvelope d := by
    have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
    have hcover : classesWith (fun E => solvableRadical E = ⊥ ∧ HasSmallFaithfulPermutationAction E) d ⊆
        classesWith HasSmallFaithfulPermutationAction d := by
      apply Set.image_mono
      exact fun _ h => ⟨h.1, h.2.2⟩
    exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
      (gWith_small_faithful_permutation_action_le_chiefFactorEnvelope d hd0)
  calc
    _ ≤ ∑ d ∈ n.divisors, chiefFactorEnvelope d * chiefFactorEnvelope n / chiefFactorEnvelope d :=
      gWith_radical_quotient_in_le_sum_chiefFactorEnvelope HasSmallFaithfulPermutationAction
        hasSmallFaithfulPermutationAction_mulEquiv_iff chiefFactorEnvelope n hn hroot
    _ = ∑ _ ∈ n.divisors, chiefFactorEnvelope n := by
      refine sum_congr rfl fun d hd => ?_
      have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
      exact Nat.mul_div_cancel_left _ (chiefFactorEnvelope_pos hd0)
    _ = n.divisors.card * chiefFactorEnvelope n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)

/-- This terminal family fits one sixty-fourth of the group count in the
wider range below the binary cutoff. -/
theorem mul_sum_binary_light_small_permutation_radical_quotient_le_wide
    {m : ℕ} (hm : 256 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn HasSmallFaithfulPermutationAction) n) ≤ g (2 ^ m) :=
  mul_sum_binary_light_le_of_chiefFactorEnvelope_wide hm _ fun n hn _ _ _ =>
    gWith_small_permutation_radical_quotient_le_mul_chiefFactorEnvelope n hn

end Erdos1160

/-- info: 'Erdos1160.mul_sum_binary_light_small_permutation_radical_quotient_le_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_light_small_permutation_radical_quotient_le_wide
