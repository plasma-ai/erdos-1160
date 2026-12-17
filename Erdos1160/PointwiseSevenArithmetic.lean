module

public import Erdos1160.OrderOneTwentyEightInvolutionLower
public import Erdos1160.PointwiseSix
public import Erdos1160.PrimeCofactor

/-!
# Prime-cofactor comparisons through exponent seven

Sylow congruences and the small complement counts give the comparisons at
orders with a unique Sylow subgroup of prime order. This leaves twelve
orders between 65 and 127 for separate group counts.
-/

@[expose] public section

namespace Erdos1160

/-- Orders requiring separate mixed and prime-power counts at exponent seven. -/
def pointwiseSevenExceptionalOrders : Finset ℕ := {72, 75, 80, 81, 90, 96, 100, 105, 108, 112, 120, 125}

private theorem small_complement_count (m : ℕ)
    (hm : m ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 18} : Finset ℕ)) : m * g m ≤ 90 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h
  · rw [h, g_prime Nat.prime_two]; decide
  · rw [h, g_prime Nat.prime_three]; decide
  · rw [h, g_four]; decide
  · rw [h, g_prime Nat.prime_five]; decide
  · rw [h, g_six]; decide
  · rw [h, g_prime Nat.prime_seven]; decide
  · rw [h]; exact (Nat.mul_le_mul_left 8 g_eight_le_five).trans (by decide)
  · rw [h, g_nine]; decide
  · rw [h, show g 10 = 2 from g_twice_prime Nat.prime_five (by decide)]; decide
  · rw [h]; exact (Nat.mul_le_mul_left 12 g_twelve_le_seven).trans (by decide)
  · rw [h]; exact (Nat.mul_le_mul_left 18 g_eighteen_le_five).trans (by decide)

private theorem small_prime_cofactor_le {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hmp : m < p)
    (hc : m ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 18} : Finset ℕ)) : g (p * m) ≤ 542 :=
  (g_prime_mul_le_of_lt hp hm hmp).trans ((small_complement_count m hc).trans (by decide))

private theorem small_coprime_cofactor_le {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hcop : p.Coprime m)
    (hDiv : ∀ d : Fin (m + 1), (d : ℕ) ∣ m → (d : ℕ) ≡ 1 [MOD p] → (d : ℕ) = 1)
    (hc : m ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 18} : Finset ℕ)) : g (p * m) ≤ 542 := by
  have hbound := g_prime_mul_le_of_unique_sylow_count hp hcop fun d hd hm' =>
    hDiv ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd hm'
  exact hbound.trans ((small_complement_count m hc).trans (by decide))

private theorem prime_le_checkpoint {p : ℕ} (hp : p.Prime) : g p ≤ 542 := by
  rw [g_prime hp]
  decide

private theorem order_65_to_72_le
    (hexceptional : ∀ k ∈ pointwiseSevenExceptionalOrders, g k ≤ 542)
    {n : ℕ} (hl : 65 ≤ n) (hu : n ≤ 72) : g n ≤ 542 := by
  interval_cases n
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 13)
      (by decide : 0 < 5) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 11)
      (by decide : 0 < 6) (by decide) (by decide)
  · exact prime_le_checkpoint (by decide : Nat.Prime 67)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 17)
      (by decide : 0 < 4) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 23)
      (by decide : 0 < 3) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_coprime_cofactor_le (by decide : Nat.Prime 7)
      (by decide : 0 < 10) (by decide) (by decide +kernel) (by decide)
  · exact prime_le_checkpoint (by decide : Nat.Prime 71)
  · exact hexceptional 72 (by decide)

private theorem order_73_to_80_le
    (hexceptional : ∀ k ∈ pointwiseSevenExceptionalOrders, g k ≤ 542)
    {n : ℕ} (hl : 73 ≤ n) (hu : n ≤ 80) : g n ≤ 542 := by
  interval_cases n
  · exact prime_le_checkpoint (by decide : Nat.Prime 73)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 37)
      (by decide : 0 < 2) (by decide) (by decide)
  · exact hexceptional 75 (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 19)
      (by decide : 0 < 4) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 11)
      (by decide : 0 < 7) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 13)
      (by decide : 0 < 6) (by decide) (by decide)
  · exact prime_le_checkpoint (by decide : Nat.Prime 79)
  · exact hexceptional 80 (by decide)

private theorem order_81_to_88_le
    (hexceptional : ∀ k ∈ pointwiseSevenExceptionalOrders, g k ≤ 542)
    {n : ℕ} (hl : 81 ≤ n) (hu : n ≤ 88) : g n ≤ 542 := by
  interval_cases n
  · exact hexceptional 81 (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 41)
      (by decide : 0 < 2) (by decide) (by decide)
  · exact prime_le_checkpoint (by decide : Nat.Prime 83)
  · simpa only [Nat.reduceMul] using small_coprime_cofactor_le (by decide : Nat.Prime 7)
      (by decide : 0 < 12) (by decide) (by decide +kernel) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 17)
      (by decide : 0 < 5) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 43)
      (by decide : 0 < 2) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 29)
      (by decide : 0 < 3) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 11)
      (by decide : 0 < 8) (by decide) (by decide)

private theorem order_89_to_96_le
    (hexceptional : ∀ k ∈ pointwiseSevenExceptionalOrders, g k ≤ 542)
    {n : ℕ} (hl : 89 ≤ n) (hu : n ≤ 96) : g n ≤ 542 := by
  interval_cases n
  · exact prime_le_checkpoint (by decide : Nat.Prime 89)
  · exact hexceptional 90 (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 13)
      (by decide : 0 < 7) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 23)
      (by decide : 0 < 4) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 31)
      (by decide : 0 < 3) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 47)
      (by decide : 0 < 2) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 19)
      (by decide : 0 < 5) (by decide) (by decide)
  · exact hexceptional 96 (by decide)

private theorem order_97_to_104_le
    (hexceptional : ∀ k ∈ pointwiseSevenExceptionalOrders, g k ≤ 542)
    {n : ℕ} (hl : 97 ≤ n) (hu : n ≤ 104) : g n ≤ 542 := by
  interval_cases n
  · exact prime_le_checkpoint (by decide : Nat.Prime 97)
  · exact (g_twice_prime_sq_le_five Nat.prime_seven (by decide)).trans (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 11)
      (by decide : 0 < 9) (by decide) (by decide)
  · exact hexceptional 100 (by decide)
  · exact prime_le_checkpoint (by decide : Nat.Prime 101)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 17)
      (by decide : 0 < 6) (by decide) (by decide)
  · exact prime_le_checkpoint (by decide : Nat.Prime 103)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 13)
      (by decide : 0 < 8) (by decide) (by decide)

private theorem order_105_to_112_le
    (hexceptional : ∀ k ∈ pointwiseSevenExceptionalOrders, g k ≤ 542)
    {n : ℕ} (hl : 105 ≤ n) (hu : n ≤ 112) : g n ≤ 542 := by
  interval_cases n
  · exact hexceptional 105 (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 53)
      (by decide : 0 < 2) (by decide) (by decide)
  · exact prime_le_checkpoint (by decide : Nat.Prime 107)
  · exact hexceptional 108 (by decide)
  · exact prime_le_checkpoint (by decide : Nat.Prime 109)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 11)
      (by decide : 0 < 10) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 37)
      (by decide : 0 < 3) (by decide) (by decide)
  · exact hexceptional 112 (by decide)

private theorem order_113_to_120_le
    (hexceptional : ∀ k ∈ pointwiseSevenExceptionalOrders, g k ≤ 542)
    {n : ℕ} (hl : 113 ≤ n) (hu : n ≤ 120) : g n ≤ 542 := by
  interval_cases n
  · exact prime_le_checkpoint (by decide : Nat.Prime 113)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 19)
      (by decide : 0 < 6) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 23)
      (by decide : 0 < 5) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 29)
      (by decide : 0 < 4) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 13)
      (by decide : 0 < 9) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 59)
      (by decide : 0 < 2) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 17)
      (by decide : 0 < 7) (by decide) (by decide)
  · exact hexceptional 120 (by decide)

private theorem order_121_to_127_le
    (hexceptional : ∀ k ∈ pointwiseSevenExceptionalOrders, g k ≤ 542)
    {n : ℕ} (hl : 121 ≤ n) (hu : n ≤ 127) : g n ≤ 542 := by
  interval_cases n
  · rw [show 121 = 11 ^ 2 by decide, g_prime_sq (by decide : Nat.Prime 11)]; decide
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 61)
      (by decide : 0 < 2) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 41)
      (by decide : 0 < 3) (by decide) (by decide)
  · simpa only [Nat.reduceMul] using small_prime_cofactor_le (by decide : Nat.Prime 31)
      (by decide : 0 < 4) (by decide) (by decide)
  · exact hexceptional 125 (by decide)
  · simpa only [Nat.reduceMul] using small_coprime_cofactor_le (by decide : Nat.Prime 7)
      (by decide : 0 < 18) (by decide) (by decide +kernel) (by decide)
  · exact prime_le_checkpoint (by decide : Nat.Prime 127)

/-- The twelve listed counts suffice to extend the pointwise comparison through exponent seven. -/
theorem pointwise_le_seven_of_exceptional_counts
    (hexceptional : ∀ k ∈ pointwiseSevenExceptionalOrders, g k ≤ 542)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 7) : g n ≤ g (2 ^ m) := by
  by_cases hm' : m ≤ 6
  · exact pointwise_le_six hn hnm hm'
  have hseven : m = 7 := by omega
  subst m
  change n ≤ 128 at hnm
  change g n ≤ g 128
  by_cases hn' : n ≤ 64
  · exact (pointwise_le_six (m := 6) hn hn' (by decide)).trans (g_pow_mono (r := 6) (s := 7) (by decide))
  by_cases hn128 : n = 128
  · exact hn128 ▸ le_rfl
  apply le_trans _ Higman.five_hundred_forty_two_le_g_one_twenty_eight
  by_cases h72 : n ≤ 72
  · exact order_65_to_72_le hexceptional (by omega) h72
  by_cases h80 : n ≤ 80
  · exact order_73_to_80_le hexceptional (by omega) h80
  by_cases h88 : n ≤ 88
  · exact order_81_to_88_le hexceptional (by omega) h88
  by_cases h96 : n ≤ 96
  · exact order_89_to_96_le hexceptional (by omega) h96
  by_cases h104 : n ≤ 104
  · exact order_97_to_104_le hexceptional (by omega) h104
  by_cases h112 : n ≤ 112
  · exact order_105_to_112_le hexceptional (by omega) h112
  by_cases h120 : n ≤ 120
  · exact order_113_to_120_le hexceptional (by omega) h120
  exact order_121_to_127_le hexceptional (by omega) (by omega)

/-- info: 'Erdos1160.pointwise_le_seven_of_exceptional_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_seven_of_exceptional_counts

end Erdos1160
