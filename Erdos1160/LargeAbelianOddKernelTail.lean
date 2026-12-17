module

public import Erdos1160.AbelianKernelMixedCubic
public import Erdos1160.AbelianOddKernelQuotientCount
public import Erdos1160.MixedElementaryExtensionFiber

/-!
# Dyadic bounds for abelian odd kernels over quotients with normal Sylow two

The fixed-quotient extension estimate is the only group-theoretic input.
The ranks of the possible kernels fit the linear term of the sharp tail.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160

/-- A fixed-quotient count implies the pointwise bound for all possible
nonzero kernel exponents at the specified odd part. -/
theorem abelianOddKernel_normalSylowTwoPrimePowerQuotient_pointwise_le
    {a b : ℕ} (hb : 1 < b) :
    (gWith (HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient b) (b * 2 ^ a) : ℝ) ≤
      (2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15 + 2 * Real.logb 2 b) *
        (b : ℝ) ^ (2 * a) * g (2 ^ a) := by
  let p := b.minFac
  let e := b.factorization p
  by_cases hprime : p.Prime ∧ p ≠ 2 ∧ b = p ^ e
  · obtain ⟨hp, hp2, hbe⟩ := hprime
    have he : 0 < e := by
      by_contra h
      have he0 : e = 0 := Nat.eq_zero_of_not_pos h
      rw [he0, pow_zero] at hbe
      omega
    have heb : e ≤ b := by
      rw [hbe]
      exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.two_le _)
    apply elementaryKernel_mixed_rank_multiplicity_paid (zero_lt_one.trans hb) heb
    calc
      _ = (gWith (HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (p ^ e))
          (2 ^ a * p ^ e) : ℝ) := by rw [← hbe, Nat.mul_comm]
      _ ≤ (e : ℝ) * ((2 : ℝ) ^ ((Real.logb 2 ((p : ℝ) ^ e)) ^ 3 / 15) *
          ((p : ℝ) ^ e) ^ (2 * a) * g (2 ^ a)) := by
        apply gWith_abelianOddKernel_normalSylowTwoPrimePowerQuotient_le hp hp2 he
        intro r hr hre
        let s := e - r
        have hsum : r + s = e := Nat.add_sub_of_le hre
        rw [← hsum]
        apply abelianKernel_mixed_count_le_of_uniform_fiber_bound (r := r) (s := s) hp hp2
        exact gWith_abelianOddKernel_normalSylowTwoQuotient_le hp hp2
          (fun N Q hN hNab hQ hNormal => by
            let : CommGroup N := { (inferInstance : Group N) with mul_comm := hNab }
            exact gWith_abelian_extensions_normal_sylow_two_le hp hp2 N hN Q hQ hNormal)
      _ = (e : ℝ) * ((2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15) *
          (b : ℝ) ^ (2 * a) * g (2 ^ a)) := by rw [← Nat.cast_pow, ← hbe]
  · have hnone (G : FiniteGrp.{0}) : ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient b G :=
      fun h => hprime ⟨h.1, h.2.1, h.2.2.1⟩
    have hz : gWith (HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient b) (b * 2 ^ a) = 0 := by
      simp [gWith, hnone]
    rw [hz, Nat.cast_zero]
    positivity

/-- Groups with a nontrivial abelian odd kernel over a quotient with
normal Sylow two fit any fixed share of the sharp dyadic tail. -/
theorem mul_sum_large_abelianOddKernel_normalSylowTwoPrimePowerQuotient_classes_le
    {M C m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m)
    (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n)) n) ≤ g (2 ^ m) := by
  apply mul_sum_large_classes_le_of_cubic_linear_kernel_bound hpower _ hm hM hbudget
  intro a b hb17 hb
  have hoddPart : oddPart (b * 2 ^ a) = b := by
    rw [mul_comm b _, oddPart, Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two hb.not_two_dvd_nat]
  rw [hoddPart]
  exact abelianOddKernel_normalSylowTwoPrimePowerQuotient_pointwise_le (by omega)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_abelianOddKernel_normalSylowTwoPrimePowerQuotient_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_abelianOddKernel_normalSylowTwoPrimePowerQuotient_classes_le
