module

public import Erdos1160.RelativeBinaryCoreCount

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SolvableOddCoreQuotient
import all Erdos1160.RelativeBinaryCoreCount

/-!
# Counting binary-core quotients with a bounded binary exponent

A bound on the binary exponent of the quotient allows the quotient census
to use the actual group counts at its possible orders.
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance smallTwoPartCoreQuotientCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The quotient by the normal core of a Sylow two subgroup has binary
exponent at most `U`. -/
def HasSmallTwoPartCoreQuotient (U : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ P : Sylow 2 G, (Nat.card (G ⧸ P.normalCore)).factorization 2 ≤ U

private theorem count_fixed_sylow_by_quotient (A : FiniteGrp.{0})
    {a u q : ℕ} (hA : Nat.card A = 2 ^ a) (hq : Odd q) (hu : u ≤ a) :
    gWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ u * q ∧
      HasEpiAndSylowModel A Q E) (2 ^ a * q) ≤
      g (2 ^ u * q) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) := by
  simpa only [true_and, and_true, gWith, g] using
    count_fixed_sylow_by_restricted_quotient A (fun _ => True) (2 ^ u * q) (2 ^ a * q) _
      (fun Q hQ _ => gWith_le_of_fixed_sylow_two_and_quotient A Q hA hQ hq hu)

/-- Sum the fixed-Sylow count over the quotient orders within the specified
binary exponent limit. -/
theorem gWith_small_two_part_core_quotient_le {a q U : ℕ} (hq : Odd q) :
    gWith (HasSmallTwoPartCoreQuotient U) (2 ^ a * q) ≤ g (2 ^ a) *
      ∑ u ∈ range (min a U + 1), g (2 ^ u * q) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) := by
  classical
  let P (u : Fin (min a U + 1)) (E : FiniteGrp.{0}) :=
    ∃ A : FiniteGrp.{0}, Nat.card A = 2 ^ a ∧
      ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ u.val * q ∧ HasEpiAndSylowModel A Q E
  have hcover (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * q)
      (h : HasSmallTwoPartCoreQuotient U E) : ∃ u, P u E := by
    obtain ⟨T, hT⟩ := h
    obtain ⟨u, hua, hQ, _⟩ := exists_card_sylow_core_quotient T hE hq.not_two_dvd_nat
    have huU : u ≤ U := by
      rw [hQ, Nat.factorization_mul (Nat.two_pow_pos u).ne' hq.pos.ne', Finsupp.add_apply,
        Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat,
        add_zero] at hT
      exact hT
    have hcard := (sylow_card_index_of_card_eq_prime_pow_mul T hE hq.not_two_dvd_nat).1
    let Q := FiniteGrp.of (E ⧸ T.normalCore)
    exact ⟨⟨u, Nat.lt_succ_of_le (le_min hua huU)⟩, FiniteGrp.of T, hcard, Q, hQ,
      QuotientGroup.mk' T.normalCore, QuotientGroup.mk'_surjective _, T, ⟨MulEquiv.refl _⟩⟩
  have hcount (u : Fin (min a U + 1)) :
      gWith (P u) (2 ^ a * q) ≤ g (2 ^ a) * (g (2 ^ u.val * q) *
        2 ^ (a * u.val + (a - u.val) ^ 2 * q.primeFactors.card + 2 * (a - u.val) * q.primeFactorsList.length)) := by
    apply gWith_by_kernel_le
    · rintro A A' E e ⟨Q, hQ, f, hf, T, ⟨j⟩⟩
      exact ⟨Q, hQ, f, hf, T, ⟨e.trans j⟩⟩
    · intro A hA
      exact count_fixed_sylow_by_quotient A hA hq
        ((Nat.le_of_lt_succ u.isLt).trans (min_le_left _ _))
  apply (Higman.gWith_le_sum_of_order_cover P hcover).trans
  refine (sum_le_sum fun u _ => hcount u).trans_eq ?_
  rw [← mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun u => g (2 ^ u * q) *
    2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length)) (min a U + 1)

end Erdos1160

/-- info: 'Erdos1160.gWith_small_two_part_core_quotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_small_two_part_core_quotient_le
