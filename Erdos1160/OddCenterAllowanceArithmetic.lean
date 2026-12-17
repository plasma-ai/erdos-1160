module

public import Erdos1160.OddCenterWeightedCensus
public import Erdos1160.BinaryCoreMixedActionTail

/-! # Bit bounds for an odd-center extension profile -/

public section

namespace Erdos1160

/-- The divisor, kernel and matrix allowances fit once their integer bit costs sum to the budget. -/
theorem oddCenterFiberAllowance_of_bits {b c k q u z l : ℕ}
    (hq : 0 < q) (hq' : q ≤ 2^z) (hk : 0 < k) (hkq : k ≤ q)
    (hpow : b+1 ≤ 2^l) (hbits : z+l+2*z+c+z*u ≤ b) :
    c ≤ b ∧ k^u ≤ oddCenterFiberAllowance q b k c := by
  classical
  have hdiv : q.divisors.card ≤ q := by
    have hs : q.divisors ⊆ Finset.Icc 1 q := by
      intro n hn
      obtain ⟨hn,_⟩ := Nat.mem_divisors.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hn hq,Nat.le_of_dvd hq hn⟩
    simpa using Finset.card_le_card hs
  have h₁ := Nat.mul_le_mul (hdiv.trans hq') hpow
  have h₂ := Nat.mul_le_mul h₁ (Nat.pow_le_pow_left (hkq.trans hq') 2)
  have h₃ := Nat.mul_le_mul_right (2^c) h₂
  have h₄ := Nat.mul_le_mul h₃ (Nat.pow_le_pow_left (hkq.trans hq') u)
  simp only [← pow_mul,← pow_add] at h₄
  have h₅ := h₄.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by simpa only [Nat.mul_comm 2 z] using hbits))
  refine ⟨by omega,?_⟩
  have hqcard : 0 < q.divisors.card := Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hq.ne'⟩⟩
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [Nat.mul_comm])

theorem binaryCoreMatrixBudget_add_one_le (a t : ℕ) :
    binaryCoreMatrixBudget a t + 1 ≤ 2^(3*max a t) := by
  let M := max a t
  have h : M^3 < (2^M)^3 := Nat.pow_lt_pow_left (Nat.lt_two_pow_self (n:=M)) (by decide)
  have h' : binaryCoreMatrixBudget a t ≤ M^3 :=
    (Nat.div_le_self ..).trans (by rw [pow_succ M 2]; exact Nat.mul_le_mul_left _ (le_max_right ..))
  rw [Nat.mul_comm 3 _, pow_mul]
  exact (Nat.succ_le_succ h').trans h

end Erdos1160

/-- info: 'Erdos1160.oddCenterFiberAllowance_of_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddCenterFiberAllowance_of_bits
