module

public import Erdos1160.BinaryHeavySmallCoreTail
public import Erdos1160.ProjectiveProductSocleQuotients

import Erdos1160.AlternatingSimpleBinaryFactor
import Erdos1160.BinaryPartProductSocle
import Erdos1160.SolvableRadicalQuotient
import all Erdos1160.RelativeBinaryCoreCount

/-!
# The binary-heavy count for alternating and projective product socles
-/

public section

open Finset

namespace Erdos1160

local instance binaryHeavyProductSoclePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The two-primary bound on each alternating or projective simple factor
bounds the two-primary part of the full group with this radical-free socle. -/
theorem binaryPartAtMostOddSquare_of_alternating_or_projective_product_socle
    (E : FiniteGrp.{0}) (hE : HasAlternatingOrProjectiveProductSocle E) :
    BinaryPartAtMostOddSquare (Nat.card E) := by
  classical
  obtain ⟨G, ⟨e⟩, k, s, F, hF, hprofile⟩ := hE
  let S (i : Fin (k + 1)) : Type := F i
  let : ∀ i, IsSimpleGroup (S i) := fun i => ((hF i).2.2).elim
    isSimpleGroup_of_alternating_simple_type isSimpleGroup_of_projective_linear_two_type
  rw [Nat.card_congr e.toEquiv]
  refine binaryPartAtMostOddSquare_of_fixed_product_socle S (fun i => (hF i).2.1) ?_ G hprofile
  intro i
  rcases (hF i).2.2 with ha | hp
  · exact binary_factor_of_alternating_simple_type ha
  · exact (outer_bounds_of_projective_linear_two_type hp).2

private abbrev mixedSocleRadicalQuotient :=
  HasSolvableRadicalQuotientIn HasAlternatingOrProjectiveProductSocle

/-- Counting the Sylow two model leaves a bounded binary exponent and a
quotient in the same family after removing the normal Sylow core. -/
private theorem gWith_mixed_socle_le_relative_binary_core {a q : ℕ} (hq : Odd q) :
    gWith mixedSocleRadicalQuotient (2 ^ a * q) ≤ g (2 ^ a) *
      ∑ u ∈ range (min a (2 * q.log2 + 1) + 1), gWith mixedSocleRadicalQuotient (2 ^ u * q) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) := by
  classical
  let B (u : ℕ) := gWith mixedSocleRadicalQuotient (2 ^ u * q) *
    2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length)
  let P (u : Fin (min a (2 * q.log2 + 1) + 1)) (E : FiniteGrp.{0}) :=
    ∃ A : FiniteGrp.{0}, Nat.card A = 2 ^ a ∧ ∃ Q : FiniteGrp.{0},
      Nat.card Q = 2 ^ (u : ℕ) * q ∧ mixedSocleRadicalQuotient Q ∧ HasEpiAndSylowModel A Q E
  have hcover (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * q)
      (hsocle : mixedSocleRadicalQuotient E) : ∃ u, P u E := by
    let T : Sylow 2 E := default
    let Q := FiniteGrp.of (E ⧸ T.normalCore)
    let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
    let D := FiniteGrp.of (Q ⧸ solvableRadical Q)
    let V := FiniteGrp.of (E ⧸ solvableRadical E)
    let e : D ≃* V := quotientSolvableRadicalEquiv T.normalCore
    have hD : HasAlternatingOrProjectiveProductSocle D :=
      (hasAlternatingOrProjectiveProductSocle_mulEquiv_iff D V e).mpr hsocle
    have hcore (U : Sylow 2 Q) : U.normalCore = ⊥ :=
      @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ T U.normalCore
        U.toSubgroup.normalCore_normal (U.isPGroup'.to_le U.normalCore_le)
    have huQ := (binaryPartAtMostOddSquare_of_radical_quotient hcore
      (binaryPartAtMostOddSquare_of_alternating_or_projective_product_socle D hD)).factorization_le_two_log2_oddPart_add_one
    obtain ⟨u, hua, hQ, _⟩ := exists_card_sylow_core_quotient T hE hq.not_two_dvd_nat
    change (Nat.card Q).factorization 2 ≤ 2 * (oddPart (Nat.card Q)).log2 + 1 at huQ
    change Nat.card Q = 2 ^ u * q at hQ
    rw [hQ, show oddPart (2 ^ u * q) = q from Nat.ordCompl_pow_mul_of_not_dvd u Nat.prime_two hq.not_two_dvd_nat,
      Nat.factorization_mul (Nat.two_pow_pos u).ne' hq.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat,
      add_zero] at huQ
    have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hE hq.not_two_dvd_nat).1
    exact ⟨⟨u, Nat.lt_succ_of_le (le_min hua huQ)⟩, FiniteGrp.of T, hT, Q, hQ, hD,
      QuotientGroup.mk' T.normalCore, QuotientGroup.mk'_surjective _, T, ⟨MulEquiv.refl _⟩⟩
  have hcount (u : Fin (min a (2 * q.log2 + 1) + 1)) :
      gWith (P u) (2 ^ a * q) ≤ g (2 ^ a) * B u := by
    apply gWith_by_kernel_le
    · rintro A A' E e ⟨Q, hQ, hD, f, hf, T, ⟨j⟩⟩
      exact ⟨Q, hQ, hD, f, hf, T, ⟨e.trans j⟩⟩
    · intro A hA
      have hu : (u : ℕ) ≤ a := (Nat.le_of_lt_succ u.isLt).trans (min_le_left _ _)
      exact count_fixed_sylow_by_restricted_quotient A mixedSocleRadicalQuotient
        (2 ^ (u : ℕ) * q) (2 ^ a * q) _
        (fun Q hQ _ => gWith_le_of_fixed_sylow_two_and_quotient A Q hA hQ hq hu)
  apply (Higman.gWith_le_sum_of_order_cover P hcover).trans
  refine (sum_le_sum (fun u _ => hcount u)).trans_eq ?_
  rw [← mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range B (min a (2 * q.log2 + 1) + 1)

/-- The mixed product-socle family with an arbitrary solvable radical fits
a binary-heavy share using only the effective two-group count. -/
theorem mul_sum_binary_heavy_mixed_socle_radical_quotient_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSolvableRadicalQuotientIn HasAlternatingOrProjectiveProductSocle) n) ≤ g (2 ^ m) :=
  mul_sum_binary_heavy_restricted_core_le (gWith mixedSocleRadicalQuotient) (gWith mixedSocleRadicalQuotient)
    hpower hM hbudget (fun _ _ hq => gWith_mixed_socle_le_relative_binary_core hq)
    gWith_mixed_socle_radical_quotient_le_mul_chiefFactorEnvelope

end Erdos1160

/-- info: 'Erdos1160.mul_sum_binary_heavy_mixed_socle_radical_quotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_binary_heavy_mixed_socle_radical_quotient_le
