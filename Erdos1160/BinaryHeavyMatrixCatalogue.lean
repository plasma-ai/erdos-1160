module

public import Erdos1160.BinaryCoreRadicalSmallQuotient
public import Erdos1160.RadicalFreeMatrixCatalogue

import Erdos1160.ChiefFactorLogBound
import Erdos1160.GroupExtensionKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.RelativeBinaryCoreCount
import Erdos1160.SylowCore
import Erdos1160.SolvableRadicalQuotient

/-!
# The binary-heavy count for radical quotient catalogues
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance binaryHeavyMatrixPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Both conditions concern actual quotients of the ambient group. -/
def HasSmallCoreWithRadicalQuotientIn (P : FiniteGrp.{0} → Prop) (n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasSmallBinaryCoreQuotientAt n G ∧ HasSolvableRadicalQuotientIn P G

/-- The Sylow core quotient exponent and the radical quotient can be restricted independently. -/
def HasBoundedCoreWithRadicalQuotientIn (P : FiniteGrp.{0} → Prop) (U : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasSmallTwoPartCoreQuotient U G ∧ HasSolvableRadicalQuotientIn P G

private theorem gWith_bounded_core_and_radical_quotient_le (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) (U : ℕ) {a q : ℕ} (hq : Odd q) :
    gWith (HasBoundedCoreWithRadicalQuotientIn P U) (2 ^ a * q) ≤ g (2 ^ a) *
      ∑ u ∈ range (min a U + 1),
        gWith (HasSolvableRadicalQuotientIn P) (2 ^ u * q) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) := by
  classical
  let R := HasSolvableRadicalQuotientIn P
  let B (u : ℕ) := gWith R (2 ^ u * q) *
    2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length)
  let X (u : Fin (min a U + 1)) (E : FiniteGrp.{0}) :=
    ∃ A : FiniteGrp.{0}, Nat.card A = 2 ^ a ∧ ∃ Q : FiniteGrp.{0},
      Nat.card Q = 2 ^ u.val * q ∧ R Q ∧ HasEpiAndSylowModel A Q E
  have hcover (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * q)
      (h : HasBoundedCoreWithRadicalQuotientIn P U E) : ∃ u, X u E := by
    obtain ⟨⟨T, hT⟩, hR⟩ := h
    obtain ⟨u, hua, hQ, _⟩ := exists_card_sylow_core_quotient T hE hq.not_two_dvd_nat
    rw [hQ, Nat.factorization_mul (Nat.two_pow_pos u).ne' hq.pos.ne', Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat,
      add_zero] at hT
    let Q := FiniteGrp.of (E ⧸ T.normalCore)
    let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
    let D := FiniteGrp.of (Q ⧸ solvableRadical Q)
    let V := FiniteGrp.of (E ⧸ solvableRadical E)
    have he : D ≃* V := quotientSolvableRadicalEquiv T.normalCore
    have hD : P D := (hP D V he).mpr hR
    have hcard := (sylow_card_index_of_card_eq_prime_pow_mul T hE hq.not_two_dvd_nat).1
    exact ⟨⟨u, Nat.lt_succ_of_le (le_min hua hT)⟩, FiniteGrp.of T, hcard, Q, hQ, hD,
      QuotientGroup.mk' T.normalCore, QuotientGroup.mk'_surjective _, T, ⟨MulEquiv.refl _⟩⟩
  have hcount (u : Fin (min a U + 1)) :
      gWith (X u) (2 ^ a * q) ≤ g (2 ^ a) * B u := by
    apply gWith_by_kernel_le
    · rintro A A' E e ⟨Q, hQ, hR, f, hf, T, ⟨j⟩⟩
      exact ⟨Q, hQ, hR, f, hf, T, ⟨e.trans j⟩⟩
    · intro A hA
      have hu : (u : ℕ) ≤ a := (Nat.le_of_lt_succ u.isLt).trans (min_le_left _ _)
      exact count_fixed_sylow_by_restricted_quotient A R (2 ^ (u : ℕ) * q) (2 ^ a * q) _
        (fun Q hQ _ => gWith_le_of_fixed_sylow_two_and_quotient A Q hA hQ hq hu)
  apply (Higman.gWith_le_sum_of_order_cover X hcover).trans
  refine (sum_le_sum (fun u _ => hcount u)).trans_eq ?_
  rw [← mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range B (min a U + 1)

private theorem gWith_small_core_and_radical_quotient_le (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F)) {a q : ℕ} (hq : Odd q) :
    gWith (HasSmallCoreWithRadicalQuotientIn P (2 ^ a * q)) (2 ^ a * q) ≤ g (2 ^ a) *
      ∑ u ∈ range (min a (2 * q.log2 + 1) + 1),
        gWith (HasSolvableRadicalQuotientIn P) (2 ^ u * q) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) := by
  have hqeq : oddPart (2 ^ a * q) = q :=
    Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two hq.not_two_dvd_nat
  rw [show HasSmallCoreWithRadicalQuotientIn P (2 ^ a * q) =
      HasBoundedCoreWithRadicalQuotientIn P (2 * q.log2 + 1) from by
    funext G
    unfold HasSmallCoreWithRadicalQuotientIn HasSmallBinaryCoreQuotientAt
      HasBoundedCoreWithRadicalQuotientIn
    rw [hqeq]]
  exact gWith_bounded_core_and_radical_quotient_le P hP (2 * q.log2 + 1) hq

/-- An envelope bound at radical-free terminal orders suffices on every
high binary-heavy row with a small Sylow core quotient. -/
theorem mul_sum_binary_heavy_small_core_radical_quotient_in_le
    (P : FiniteGrp.{0} → Prop) (hP : ∀ E F : FiniteGrp.{0}, (E ≃* F) → (P E ↔ P F))
    (hroot : ∀ d, 0 < d → gWith (fun E => solvableRadical E = ⊥ ∧ P E) d ≤ chiefFactorEnvelope d)
    {M C L m : ℕ} (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2))
    (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSmallCoreWithRadicalQuotientIn P n) n) ≤ g (2 ^ m) := by
  apply mul_sum_binary_heavy_restricted_core_le
    (fun n => gWith (HasSmallCoreWithRadicalQuotientIn P n) n) (gWith (HasSolvableRadicalQuotientIn P))
    hpower hM hbudget (fun _ _ hq => gWith_small_core_and_radical_quotient_le P hP hq)
  intro n hn
  calc
    _ ≤ ∑ d ∈ n.divisors, chiefFactorEnvelope d * chiefFactorEnvelope n / chiefFactorEnvelope d :=
      gWith_radical_quotient_in_le_sum_chiefFactorEnvelope P hP chiefFactorEnvelope n hn
        (fun d hd => hroot d (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn))
    _ = ∑ _ ∈ n.divisors, chiefFactorEnvelope n := by
      refine sum_congr rfl fun d hd => ?_
      exact Nat.mul_div_cancel_left _ (chiefFactorEnvelope_pos (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn))
    _ = n.divisors.card * chiefFactorEnvelope n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self n)

/-- A balanced radical quotient suffices for the small-core condition for every solvable radical. -/
theorem hasSmallCoreWithRadicalQuotientIn_of_balanced {P : FiniteGrp.{0} → Prop}
    {E : FiniteGrp.{0}} {n : ℕ} (hE : Nat.card E = n) (hP : HasSolvableRadicalQuotientIn P E)
    (hbal : BinaryPartAtMostOddSquare (Nat.card (E ⧸ solvableRadical E))) :
    HasSmallCoreWithRadicalQuotientIn P n E := by
  let T : Sylow 2 E := default
  let : Group.IsNilpotent T.normalCore := (T.isPGroup'.to_le T.normalCore_le).isNilpotent
  have he := quotientSolvableRadicalEquiv T.normalCore
  exact ⟨hasSmallBinaryCoreQuotientAt_of_radical_quotient (hE ▸ Nat.card_pos) hE T
    ((Nat.card_congr he.toEquiv).symm ▸ hbal), hP⟩

end Erdos1160
