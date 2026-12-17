module

public import Erdos1160.SimpleSylowDivisorSolvability
public import Erdos1160.OddParts
import Erdos1160.SylowCore
import Erdos1160.FiniteOddNonsolvableCounts
import OddOrder.FeitThompson
import OddOrder.Isaacs.Ch05_Transfer.Main

/-! # Finite simple order restrictions from Frobenius' normal complement theorem -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Some distinct prime of the order divides a short cyclotomic factor at p. -/
def HasFrobeniusPrimeWitness (n p : ℕ) : Prop :=
  ∃ q ∈ n.primeFactors, q ≠ p ∧ ∃ e ∈ Icc 1 (n.factorization p), q ∣ p ^ e - 1

/-- The necessary Frobenius tests at every prime factor of the order. -/
def FrobeniusSimpleOrderCondition (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, HasFrobeniusPrimeWitness n p

instance (n p : ℕ) : Decidable (HasFrobeniusPrimeWitness n p) := by
  unfold HasFrobeniusPrimeWitness
  infer_instance

instance (n : ℕ) : Decidable (FrobeniusSimpleOrderCondition n) := by
  unfold FrobeniusSimpleOrderCondition
  infer_instance

private theorem normal_complement_of_no_frobenius_prime_witness {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (h : ¬ HasFrobeniusPrimeWitness (Nat.card G) p) :
    OddOrder.Isaacs.Ch05.HasNormalPComplement p G := by
  let n := Nat.card G
  let m := ordCompl[p] n
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl Fact.out Nat.card_pos.ne'
  apply OddOrder.Isaacs.Ch05.hasNormalPComplement_of_no_prime_dvd_pow_sub_one
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm hpm
  intro q e hq hdiv he hea hd
  apply h
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hdiv.trans (Nat.ordCompl_dvd n p), Nat.card_pos.ne'⟩,
    fun eq => hpm (eq ▸ hdiv), e, mem_Icc.mpr ⟨he, hea⟩, hd⟩

/-- At the binary prime a failed witness forces solvability of the whole group. -/
theorem isSolvable_of_no_frobenius_binary_witness (G : FiniteGrp.{0})
    (h : ¬ HasFrobeniusPrimeWitness (Nat.card G) 2) : Group.IsSolvable G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  obtain ⟨N, hN, hcomp⟩ := normal_complement_of_no_frobenius_prime_witness h
  let : N.Normal := hN
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (two_pow_mul_oddPart (Nat.card G)).symm
    (odd_oddPart Nat.card_pos.ne').not_two_dvd_nat
  have hcardN := (hcomp P).index_eq_card.symm.trans hindex
  have hcardQ := N.index_eq_card.symm.trans ((hcomp P).symm.index_eq_card.trans hP)
  let : Group.IsSolvable N := OddOrder.feitThompson (G := N) (hcardN.symm ▸ odd_oddPart Nat.card_pos.ne')
  let : Group.IsNilpotent (G ⧸ N) := (IsPGroup.of_card (p := 2) hcardQ).isNilpotent
  exact Group.isSolvable_of_subgroup_quotient N

/-- Every prime in the order of a nonabelian simple group satisfies the Frobenius test. -/
theorem frobeniusSimpleOrderCondition_of_nonsolvable_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hn : ¬ Group.IsSolvable G) : FrobeniusSimpleOrderCondition (Nat.card G) := by
  intro p hp
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  let P : Sylow p G := default
  by_contra h
  obtain ⟨N, hnormal, hcomp⟩ := normal_complement_of_no_frobenius_prime_witness h
  let : N.Normal := hnormal
  let m := ordCompl[p] (Nat.card G)
  have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl Fact.out Nat.card_pos.ne'
  have hcard := (Nat.ordProj_mul_ordCompl_eq_self (Nat.card G) p).symm
  obtain ⟨_, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hcard hpm
  have hN : Nat.card N = m := (hcomp P).index_eq_card.symm.trans hindex
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with hbot | htop
  · have hm : m = 1 := by simpa only [hbot, Subgroup.card_bot] using hN.symm
    change Nat.card G = p ^ (Nat.card G).factorization p * m at hcard
    rw [hm, mul_one] at hcard
    let : Group.IsNilpotent G := (IsPGroup.of_card hcard).isNilpotent
    exact hn inferInstance
  · have hm : Nat.card G = m := by simpa only [htop, Subgroup.card_top] using hN
    exact hpm (hm ▸ Nat.dvd_of_mem_primeFactors hp)

/-- A failed test on every possible nonsolvable simple divisor gives solvability at the
ambient order, even when some primes of that order are absent from the simple factors. -/
theorem isSolvable_of_no_frobenius_simple_divisor {n : ℕ}
    (h : ∀ s ∈ n.divisors, 3 ≤ s.primeFactors.card → ¬ FrobeniusSimpleOrderCondition s)
    (G : FiniteGrp.{0}) (hG : Nat.card G = n) : Group.IsSolvable G := by
  apply isSolvable_of_simple_divisor_orders _ G hG
  intro H hd hs
  let : IsSimpleGroup H := hs
  by_contra hns
  have hthree := mt (isSolvable_of_primeFactors_card_le_two H) hns
  exact h _ (Nat.mem_divisors.mpr ⟨hd, hG ▸ Nat.card_pos.ne'⟩) (by omega)
    (frobeniusSimpleOrderCondition_of_nonsolvable_simple H hns)

/-- These two exponent-thirteen orders have no binary witness. -/
theorem isSolvable_of_card_5104_or_6760 (G : FiniteGrp.{0}) (h : Nat.card G = 5104 ∨ Nat.card G = 6760) :
    Group.IsSolvable G := by
  apply isSolvable_of_no_frobenius_binary_witness
  rcases h with h | h <;> rw [h] <;> decide +kernel

end Erdos1160
