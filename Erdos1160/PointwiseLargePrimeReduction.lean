module

public import Erdos1160.FiveFactorPointwise
import Erdos1160.FourTimesOddPointwise
import Erdos1160.PointwiseFirstDyadic

/-! # Removing orders with a prime larger than its cofactor -/

@[expose] public section

namespace Erdos1160

/-- To prove the original conjecture it suffices to compare the remaining
orders at their first dyadic cutoff. A prime exceeding its cofactor reduces
the comparison to the strictly smaller cofactor. -/
theorem pointwise_iff_no_large_prime_remainder :
    (∀ n m : ℕ, 0 < n → n ≤ 2 ^ m → g n ≤ g (2 ^ m)) ↔
      ∀ n : ℕ, 0 < n → (8 ∣ n ∨ 12 ∣ n) → 6 ≤ n.primeFactorsList.length →
        1 < oddPart n → (∀ p ∈ n.primeFactors, p ^ 2 ≤ n) →
        g n ≤ g (2 ^ Nat.clog 2 n) := by
  constructor
  · intro h n hn _ _ _ _
    exact h n _ hn (Nat.le_pow_clog (by decide) n)
  · intro h n m hn hnm
    have hfirst (u : ℕ) : 0 < u → g u ≤ g (2 ^ Nat.clog 2 u) := by
      induction u using Nat.strong_induction_on with
      | h u ih =>
        intro hu
        have hdy := Nat.le_pow_clog (by decide : 1 < 2) u
        by_cases hf : u.primeFactorsList.length ≤ 5
        · exact g_le_g_two_pow_of_primeFactorsList_length_le_five hu hdy hf
        by_cases hd : 8 ∣ u ∨ 12 ∣ u
        · by_cases hodd : 1 < oddPart u
          · by_cases hprime : ∀ p ∈ u.primeFactors, p ^ 2 ≤ u
            · exact h u hu hd (by omega) hodd hprime
            push Not at hprime
            obtain ⟨p, hp, hbig⟩ := hprime
            obtain ⟨hprim, ⟨b, hnb⟩, _⟩ := Nat.mem_primeFactors.mp hp
            have hb₀ : b ≠ 0 := by rintro rfl; simp_all
            have hbp : b < p := by
              rw [hnb, pow_two] at hbig
              exact (Nat.mul_lt_mul_left hprim.pos).mp hbig
            have hbu : b < u := by
              rw [hnb]
              simpa using Nat.mul_lt_mul_of_pos_right hprim.one_lt (Nat.pos_of_ne_zero hb₀)
            rw [hnb] at hdy ⊢
            exact g_prime_mul_le_g_two_pow_of_cofactor_pointwise hprim hbp hdy
              (ih b hbu (Nat.pos_of_ne_zero hb₀))
          · have hone : oddPart u = 1 := by have := (odd_oddPart hu.ne').pos; omega
            have hsize := two_pow_mul_oddPart u
            rw [hone, mul_one] at hsize
            calc
              g u = g (2 ^ u.factorization 2) := congrArg g hsize.symm
              _ ≤ _ := g_pow_mono
                ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hsize.le.trans hdy))
        · exact g_le_g_two_pow_of_not_eight_or_twelve_dvd
            (fun he => hd (Or.inl he)) (fun he => hd (Or.inr he)) hdy
    exact (hfirst n hn).trans (g_pow_mono (Nat.clog_le_of_le_pow hnm))

end Erdos1160

/-- info: 'Erdos1160.pointwise_iff_no_large_prime_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_iff_no_large_prime_remainder
