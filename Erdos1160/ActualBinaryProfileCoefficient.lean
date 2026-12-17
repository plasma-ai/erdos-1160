module

public import Erdos1160.ActualBinaryQuotientProfiles
public import Erdos1160.VariableOddCoreCoefficient

/-! # The census cost of individual canonical binary quotient exponents -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The two terms encode the marked permutation action and the remaining odd generators. -/
def actualBinaryProfileSet (a q t : ℕ) : Finset ℕ :=
  (range (min a q + 1)).filter (fun u => 64 * (q * (u + (q.log2 + 1) * q.primeFactorsList.length)) ≤ a ^ 2 * t)

theorem gWith_actual_binary_profile_le {a q t : ℕ} (hq : Odd q) :
    gWith (HasBinaryCoreExponentIn (actualBinaryProfileSet a q t)) (2 ^ a * q) ≤
      g (2 ^ a) * 2 ^ (a + 2 * a ^ 2 + a ^ 2 * t / 64 + a * (q.log2 + 3)) := by
  classical
  let S := (range (min a q + 1)).filter (· ∈ actualBinaryProfileSet a q t)
  let s := q.log2 + 1
  let w := q.primeFactorsList.length
  let z := 2 * a ^ 2 + a ^ 2 * t / 64 + a * (q.log2 + 3)
  have hfac : q.factorial ^ w ≤ 2 ^ (q * (s * w)) := by
    have hqf : q.factorial ≤ 2 ^ (s * q) := by
      rw [pow_mul]
      exact (Nat.factorial_le_pow q).trans (Nat.pow_le_pow_left (Nat.lt_log2_self (n := q)).le _)
    exact (Nat.pow_le_pow_left hqf w).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have h3 : 3 * q ≤ 2 ^ (q.log2 + 3) := by
    change 3 * q ≤ 2 ^ (s + 2)
    rw [pow_add, Nat.mul_comm (2 ^ s)]
    exact Nat.mul_le_mul (by decide : 3 ≤ 2 ^ 2) (Nat.lt_log2_self (n := q)).le
  have hrow (u : ℕ) (hu : u ∈ S) :
      (2 ^ (a * (a - u) + u * q) * q.factorial ^ w) *
        (2 ^ (a * u + (a - u) ^ 2) * (3 * q) ^ (a - u)) ≤ 2 ^ z := by
    have hmem := (mem_filter.mp hu).2
    have hcut := (mem_filter.mp hmem).2
    have hua := (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hu).1)).trans (min_le_left _ _)
    have h₁ : q * (u + s * w) ≤ a ^ 2 * t / 64 := (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm 64] using hcut)
    have h₂ : a * (a - u) + a * u = a ^ 2 := by rw [← mul_add, Nat.sub_add_cancel hua, pow_two]
    have h₃ := Nat.pow_le_pow_left (Nat.sub_le a u) 2
    have h₄ : a - u ≤ a := Nat.sub_le ..
    have h₅ : (3 * q) ^ (a-u) ≤ 2 ^ (a * (q.log2 + 3)) := by
      rw [Nat.mul_comm a, pow_mul]
      exact (Nat.pow_le_pow_left h3 _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) h₄)
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ hfac) (Nat.mul_le_mul_left _ h₅)).trans
    simp only [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [z]
    rw [mul_add, Nat.mul_comm q u] at h₁
    omega
  apply (gWith_actual_binary_quotient_exponents_le hq (actualBinaryProfileSet a q t)).trans
  apply Nat.mul_le_mul_left
  change (∑ u ∈ S, _) ≤ _
  have hc : S.card ≤ 2 ^ a := (card_filter_le _ _).trans (by rw [card_range]; exact (Nat.add_le_add_right (min_le_left _ _) 1).trans (Nat.lt_two_pow_self (n := a)))
  calc
    _ ≤ ∑ _ ∈ S, 2 ^ z := sum_le_sum hrow
    _ = S.card * 2 ^ z := by simp
    _ ≤ 2 ^ a * 2 ^ z := Nat.mul_le_mul_right _ hc
    _ = _ := by rw [← pow_add]; congr 1; dsimp [z]; ring

end Erdos1160
