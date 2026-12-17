module

public import Erdos1160.BinaryLightChiefFactorTail
public import Erdos1160.OddRadicalFreeEnvelopeArithmetic
public import Erdos1160.RadicalFreeSimpleTypeCensus
public import Erdos1160.SolvableRadicalChiefFactorEnvelope

import Erdos1160.SmallValues

/-!
# Odd-part bounds from a simple-type census
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The radical-free terminal census supplies the chief-factor envelope
for groups of any positive order. -/
theorem g_le_mul_chiefFactorEnvelope_of_simple_type_census {n : ℕ} (hn : 0 < n)
    (hOuter : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2)
    (hCensus : ∀ d, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) d ≤
      d ^ (2 * d.primeFactorsList.length - 4)) :
    g n ≤ n * chiefFactorEnvelope n := by
  refine g_le_mul_chiefFactorEnvelope_of_radical_free_bound n hn fun d hd => ?_
  by_cases h : d = 1
  · subst d
    have hcount : gWith (fun E => solvableRadical E = ⊥) 1 ≤ g 1 :=
      Set.ncard_le_ncard (Set.image_mono fun _ hg => hg.1) (classes_finite _)
    simpa only [g_one, chiefFactorEnvelope, chiefFactorWeight, Nat.primeFactors_one,
      Finset.prod_empty, Nat.one_pow, Nat.mul_one] using hcount
  · have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
    have hcount := gWith_radical_free_le_of_simple_type_census (n := d) (by omega) hOuter hCensus
    refine hcount.trans ?_
    unfold chiefFactorEnvelope
    conv_lhs => rw [← Nat.mul_one (d ^ (2 * d.primeFactorsList.length))]
    apply Nat.mul_le_mul_left
    exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

/-- The simple-type census and the outer automorphism bound pay for all
orders in the wider binary-light range. -/
theorem mul_sum_binary_light_le_of_simple_type_census {m : ℕ} (hm : 256 ≤ m)
    (hOuter : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2)
    (hCensus : ∀ d, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) d ≤
      d ^ (2 * d.primeFactorsList.length - 4)) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m, g n) ≤
      g (2 ^ m) :=
  mul_sum_binary_light_le_of_chiefFactorEnvelope_wide hm g
    (fun _ hn _ _ _ => g_le_mul_chiefFactorEnvelope_of_simple_type_census hn hOuter hCensus)

/-- With the simple-type census, only the finite small terminal cases
remain for the nonsolvable odd-order envelope. -/
theorem finiteNonsolvableOddCountBound_of_simple_type_census {T : ℕ}
    (hOuter : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H →
      Nat.card (OuterAutomorphismGroup H) ≤ Nat.card H ^ 2)
    (hCensus : ∀ d, gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) d ≤
      d ^ (2 * d.primeFactorsList.length - 4))
    (hsmall : ∀ n : ℕ, 1 < n → n < 2 ^ 40 → n < 2 ^ T → Odd n → ¬ OddOrderSolvabilityCriterion n →
      (gWith (fun G => solvableRadical G = ⊥) n : ℝ) ≤
        (1 / 1600 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope n) :
    FiniteNonsolvableOddCountBound T :=
  finiteNonsolvableOddCountBound_of_polynomial_and_small_radical_free
    (fun _ hn _ _ _ => gWith_radical_free_le_of_simple_type_census
      ((by decide : 1 < 2 ^ 40).trans_le hn) hOuter hCensus) hsmall

end Erdos1160

/-- info: 'Erdos1160.mul_sum_binary_light_le_of_simple_type_census' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_light_le_of_simple_type_census
