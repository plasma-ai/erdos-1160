module

public import Erdos1160.BinaryLinearCoreSolution
import all Erdos1160.VariableOddCoreRange

/-! # Growing odd parts beyond the previous order and binary-core tests -/

public section

namespace Erdos1160

/-- On these rows the odd part can grow exponentially with the binary exponent. The previous three tests fail for every group. -/
theorem separated_binary_linear_core_rows {q a : ℕ} (hq : Odd q) (hs : 256 ≤ q.log2 + 1)
    (ha : a ≤ 2 * (q.log2 + 1)) :
    let n := 2 ^ a * q
    let m := a + 1 + (q.log2 + 1)
    n < 2 ^ m ∧ ¬ VariableOddOrder m n ∧ ∀ G : FiniteGrp.{0},
      ¬ AffordableActualBinaryProfile m n G ∧ ¬ OddHolomorphCoreClass m n G ∧
        (Nat.card G = n → ∀ P : Sylow 2 G, Subgroup.centralizer (P.normalCore : Set G) ≤ P.normalCore →
          64 * Group.rank (G ⧸ P.normalCore) ≤ q.log2 + 1 → BinaryLinearCoreClass m n G) := by
  let s := q.log2 + 1
  let n := 2 ^ a * q
  let m := a + 1 + s
  have hs' : 256 ≤ s := hs
  have ha' : a ≤ 2 * s := ha
  have hfac : n.factorization 2 = a := by
    rw [show n = 2 ^ a * q from rfl, Nat.factorization_mul (Nat.two_pow_pos a).ne' hq.pos.ne',
      Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat, add_zero]
  have ho : oddPart n = q := Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two hq.not_two_dvd_nat
  have ht : m - (a + 1) = s := by dsimp [m]; omega
  have hgap : (2 * s) ^ 2 ≤ q := (four_log_square_le_two_pow q.log2 (by omega)).trans (Nat.log2_self_le hq.pos.ne')
  have hsq : a ^ 2 ≤ q := (Nat.pow_le_pow_left ha' 2).trans hgap
  have hn : n < 2 ^ m := by
    have h := Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n := q)) (Nat.two_pow_pos a)
    apply h.trans_le
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [m, s]; omega)
  change n < 2 ^ m ∧ ¬ VariableOddOrder m n ∧ _
  refine ⟨hn, ?_, ?_⟩
  · intro h
    change VariableOddCoreRange (n.factorization 2) (oddPart n) (m - (n.factorization 2 + 1)) ∨
      VariableOddBinaryLightOrder m n at h
    unfold VariableOddBinaryLightOrder at h
    rw [hfac, ho, ht] at h
    rcases h with h | h
    · have hp := Nat.mul_le_mul_right s ha'
      nlinarith only [h.2.2, hp, hgap, hq.pos]
    · change a < m - (a + 1) ∧ 128 * q ≤ (m - (a + 1)) ^ 2 at h
      rw [ht] at h
      nlinarith only [h.2, hgap, hq.pos]
  · intro G
    change ¬ AffordableActualBinaryProfile m n G ∧ ¬ OddHolomorphCoreClass m n G ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, _, P, hP⟩
      rw [hfac, ho, ht] at hP
      have hh := (Finset.mem_filter.mp hP).2
      let u := (Nat.card (G ⧸ P.normalCore)).factorization 2
      change 64 * (q * (u + s * q.primeFactorsList.length)) ≤ a ^ 2 * s at hh
      have hlen : 1 ≤ q.primeFactorsList.length := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr (by nlinarith only [hgap, hs']))
      have hl : s ≤ u + s * q.primeFactorsList.length := by
        have := Nat.mul_le_mul_left s hlen
        omega
      have hp := Nat.mul_le_mul_left 64 (Nat.mul_le_mul_left q hl)
      have hqs : 0 < q * s := Nat.mul_pos hq.pos (by omega)
      nlinarith only [Nat.mul_le_mul_right s hsq, hh, hp, hqs]
    · intro h
      have hh := h.2.2.1
      rw [hfac, ho] at hh
      change 64 * s ≤ a at hh
      omega
    · intro hG P hC hr
      apply binaryLinearCoreClass_of_quotient_rank P hG hC
      · rw [hfac, ht]; exact hs'
      · rw [hfac, ht]; exact hr

end Erdos1160

/-- info: 'Erdos1160.separated_binary_linear_core_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.separated_binary_linear_core_rows
