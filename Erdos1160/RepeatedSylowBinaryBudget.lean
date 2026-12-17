module

public import Erdos1160.RepeatedSylowAutomorphismBound
public import Erdos1160.HighCoreSocleFactorObstruction
import all Erdos1160.PiSimpleOuterAutomorphismOrder

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The shared binary divisor of the two linear terms divides their difference after subtracting k copies of p - 1. -/
theorem repeated_sylow_linear_binary_parts_le {k p : ℕ} (hk : 0 < k) (hp : p.Prime) :
    ordProj[2] (p - 1) * ordProj[2] (k * p + 1) ≤ (k + 1) * (k * p + 1) := by
  have ha : p - 1 ≠ 0 := by have := hp.one_lt; omega
  have hsmall (x : ℕ) (h₁ : x ∣ p - 1) (h₂ : x ∣ k * p + 1) : x ≤ k + 1 := by
    have h := Nat.dvd_sub h₂ (dvd_mul_of_dvd_right h₁ k)
    have he : k * p + 1 - k * (p - 1) = k + 1 := by rw [Nat.mul_sub,Nat.mul_one]; have := Nat.le_mul_of_pos_right k hp.pos; omega
    exact Nat.le_of_dvd (by omega) (he ▸ h)
  by_cases hle : (p - 1).factorization 2 ≤ (k * p + 1).factorization 2
  · apply Nat.mul_le_mul _ (Nat.ordProj_le 2 (by omega))
    apply hsmall _ (Nat.ordProj_dvd _ 2)
    exact (pow_dvd_pow 2 hle).trans (Nat.ordProj_dvd _ 2)
  · rw [Nat.mul_comm (ordProj[2] (p - 1))]
    apply Nat.mul_le_mul
    · apply hsmall _ _ (Nat.ordProj_dvd _ 2)
      exact (pow_dvd_pow 2 (by omega : (k * p + 1).factorization 2 ≤ (p-1).factorization 2)).trans (Nat.ordProj_dvd _ 2)
    · exact (Nat.ordProj_le 2 ha).trans (by have := Nat.le_mul_of_pos_left p hk; omega)

/-- The exact binary charge omits all odd factors of the permutation normalizer. -/
theorem binary_mulAut_le_repeated_sylow {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p k : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p)
    (hp : Odd p) (hk : 0 < k) (hc : Nat.card (Sylow p G) = k*p+1) :
    ordProj[2] (Nat.card (MulAut G)) ≤ ordProj[2] (p-1) * ordProj[2] (k*p+1) * ordProj[2] k.factorial := by
  have hp' : p.Prime := Fact.out
  have hpm : 0 < p-1 := by have := hp'.one_lt; omega
  have hn : p^k * k.factorial ≠ 0 := mul_ne_zero (pow_ne_zero _ hp'.ne_zero) k.factorial_ne_zero
  have hn' := mul_ne_zero hn hpm.ne'
  have hr : k*p+1 ≠ 0 := Nat.succ_ne_zero _
  have h := Nat.ordProj_dvd_ordProj_of_dvd (mul_ne_zero hn' hr) (card_mulAut_dvd_repeated_prime_sylow P hP hk hc) 2
  have he : ordProj[2] (p^k) = 1 := by
    rw [Nat.factorization_eq_zero_of_not_dvd (hp.pow.not_two_dvd_nat),pow_zero]
  have hl := Nat.le_of_dvd (Nat.ordProj_pos _ _) h
  rwa [Nat.ordProj_mul 2 hn' hr,Nat.ordProj_mul 2 hn hpm.ne',
    Nat.ordProj_mul 2 (pow_ne_zero _ hp'.ne_zero) k.factorial_ne_zero,he,one_mul,
    show ordProj[2] k.factorial * ordProj[2] (p-1) * ordProj[2] (k*p+1) =
      ordProj[2] (p-1) * ordProj[2] (k*p+1) * ordProj[2] k.factorial by ring] at hl

/-- The number of nontrivial Sylow orbits can grow, with one bit per orbit and a quadratic factor in their number. -/
theorem binary_mulAut_le_growing_sylow {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p k : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p)
    (hp : Odd p) (hk : 0 < k) (hc : Nat.card (Sylow p G) = k*p+1) :
    ordProj[2] (Nat.card (MulAut G)) ≤ (k+1)*(k*p+1)*2^k :=
  (binary_mulAut_le_repeated_sylow P hP hp hk hc).trans
    (Nat.mul_le_mul (repeated_sylow_linear_binary_parts_le hk (Fact.out : p.Prime))
      (pow_factorial_factorization_le_two_pow Nat.prime_two k))

/-- The exact factor charge used by the radical-free terminal cutoff. -/
theorem factor_binary_charge_le_of_aut {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : ¬ IsMulCommutative G) {b : ℕ} (h : 2 * ordProj[2] (Nat.card (MulAut G)) ≤ b) :
    2 * ordProj[2] (Nat.card G) * ordProj[2] (Nat.card (OuterAutomorphismGroup G)) ≤ b := by
  have hz : center G = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right
    (fun he => hG (center_eq_top_iff.mp he))
  rwa [card_mulAut_eq_card_outer_mul_card hz,Nat.ordProj_mul 2 Nat.card_pos.ne' Nat.card_pos.ne',
    Nat.mul_comm (ordProj[2] (Nat.card (OuterAutomorphismGroup G))),← Nat.mul_assoc] at h

end Erdos1160
