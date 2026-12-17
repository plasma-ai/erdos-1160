module

public import Erdos1160.OrderTwoFiftySixLower
public import Erdos1160.PointwiseSeven
public import Erdos1160.PrimeCofactor

/-!
# Prime-cofactor comparisons through exponent eight

The Sylow congruences certify the normal prime-order reduction for the
listed prime and cofactor pairs. The remaining orders require separate counts.
-/

@[expose] public section

namespace Erdos1160

/-- Orders remaining after the prime-cofactor comparisons at exponent eight. -/
def pointwiseEightExceptionalOrders : Finset ℕ :=
  {132, 144, 147, 150, 160, 162, 168, 180, 192, 196, 200, 210, 216, 224, 225, 240, 243, 250, 252}

private def smallCofactors : Finset ℕ :=
  {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 25, 26, 27, 49}

set_option maxHeartbeats 1000000 in
private theorem small_cofactor_count (m : ℕ) (hm : m ∈ smallCofactors) : m * g m ≤ 224 := by
  simp only [smallCofactors, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h
  · rw [h, g_prime Nat.prime_two]; decide
  · rw [h, g_prime Nat.prime_three]; decide
  · rw [h, g_four]; decide
  · rw [h, g_prime Nat.prime_five]; decide
  · rw [h, g_six]; decide
  · rw [h, g_prime Nat.prime_seven]; decide
  · rw [h]; exact (Nat.mul_le_mul_left 8 g_eight_le_five).trans (by decide)
  · rw [h, g_nine]; decide
  · rw [h, show g 10 = 2 from g_twice_prime Nat.prime_five (by decide)]; decide
  · rw [h, g_prime (by decide : Nat.Prime 11)]; decide
  · rw [h]; exact (Nat.mul_le_mul_left 12 g_twelve_le_seven).trans (by decide)
  · rw [h, g_prime (by decide : Nat.Prime 13)]; decide
  · rw [h, show g 14 = 2 from g_twice_prime Nat.prime_seven (by decide)]; decide
  · rw [h, g_fifteen]; decide
  · rw [h]; exact Nat.mul_le_mul_left 16 g_sixteen_le_fourteen
  · rw [h]; exact (Nat.mul_le_mul_left 18 g_eighteen_le_five).trans (by decide)
  · rw [h]
    have h20 := g_prime_mul_le_of_lt (m := 4) Nat.prime_five (by decide) (by decide)
    rw [g_four] at h20
    exact (Nat.mul_le_mul_left 20 h20).trans (by decide : 20 * (4 * 2) ≤ 224)
  · rw [h]
    have h21 := g_prime_mul_le_of_lt (m := 3) Nat.prime_seven (by decide) (by decide)
    rw [g_prime Nat.prime_three] at h21
    exact (Nat.mul_le_mul_left 21 h21).trans (by decide : 21 * (3 * 1) ≤ 224)
  · rw [h, show g 25 = 2 from g_prime_sq Nat.prime_five]; decide
  · rw [h, show g 26 = 2 from g_twice_prime (by decide : Nat.Prime 13) (by decide)]; decide
  · rw [h, g_twenty_seven]; decide
  · rw [h, show g 49 = 2 from g_prime_sq Nat.prime_seven]; decide

private def primeCofactorPairs : List (ℕ × ℕ) :=
  [
  (43, 3), (13, 10), (19, 7), (67, 2), (5, 27), (17, 8), (23, 6), (7, 20),
  (47, 3), (71, 2), (13, 11), (29, 5), (73, 2), (37, 4), (19, 8), (17, 9),
  (11, 14), (31, 5), (13, 12), (79, 2), (53, 3), (23, 7), (41, 4), (11, 15),
  (83, 2), (17, 10), (19, 9), (43, 4), (29, 6), (7, 25), (11, 16), (59, 3),
  (89, 2), (7, 26), (61, 3), (23, 8), (37, 5), (31, 6), (17, 11), (47, 4),
  (7, 27), (19, 10), (97, 2), (13, 15), (11, 18), (67, 3), (101, 2), (29, 7),
  (17, 12), (41, 5), (103, 2), (23, 9), (13, 16), (19, 11), (53, 4), (71, 3),
  (107, 2), (43, 5), (31, 7), (109, 2), (73, 3), (11, 20), (17, 13), (37, 6),
  (113, 2), (19, 12), (23, 10), (11, 21), (29, 8), (13, 18), (47, 5), (59, 4),
  (79, 3), (17, 14), (61, 4), (5, 49), (41, 6), (19, 13), (31, 8), (83, 3),
  (23, 11), (127, 2), (17, 15)
  ]

private theorem primeCofactorPairs_valid : ∀ x ∈ primeCofactorPairs,
    x.1.Prime ∧ 0 < x.2 ∧ x.1.Coprime x.2 ∧ x.2 ∈ smallCofactors ∧
    (∀ d : Fin (x.2 + 1), (d : ℕ) ∣ x.2 → (d : ℕ) ≡ 1 [MOD x.1] → (d : ℕ) = 1) := by
  decide +kernel

private theorem primeCofactorPair_count {p m : ℕ} (h : (p, m) ∈ primeCofactorPairs) :
    g (p * m) ≤ 20940 := by
  obtain ⟨hp, hm, hcop, hm_small, hSylow⟩ := primeCofactorPairs_valid (p, m) h
  have hsplit := g_prime_mul_le_of_unique_sylow_count hp hcop fun d hd hc =>
    hSylow ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd hc
  exact hsplit.trans ((small_cofactor_count m hm_small).trans (by decide))

private theorem order_eight_coverage (n : Fin 256) (hn : 128 < n.val) :
    n.val ∈ pointwiseEightExceptionalOrders ∨ n.val.Prime ∨ n.val = 169 ∨ n.val = 242 ∨
      primeCofactorPairs.any (fun x => x.1 * x.2 == n.val) = true := by
  have h : ∀ n : Fin 256, 128 < n.val →
      n.val ∈ pointwiseEightExceptionalOrders ∨ n.val.Prime ∨ n.val = 169 ∨ n.val = 242 ∨
        primeCofactorPairs.any (fun x => x.1 * x.2 == n.val) = true := by
    decide +kernel
  exact h n hn

/-- The exceptional counts suffice for the pointwise comparison through exponent eight. -/
theorem pointwise_le_eight_of_exceptional_counts
    (hcounts : ∀ n ∈ pointwiseEightExceptionalOrders, g n ≤ 20940)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 8) : g n ≤ g (2 ^ m) := by
  by_cases h7 : m ≤ 7
  · exact pointwise_le_seven hn hnm h7
  have h8 : m = 8 := by omega
  subst m
  change n ≤ 256 at hnm
  change g n ≤ g 256
  by_cases hn128 : n ≤ 128
  · exact (pointwise_le_seven (m := 7) hn hn128 (by decide)).trans
      (g_pow_mono (r := 7) (s := 8) (by decide))
  by_cases hn256 : n = 256
  · rw [hn256]
  apply le_trans _ Higman.twenty_thousand_nine_hundred_forty_le_g_two_fifty_six
  obtain h | hp | h | h | h := order_eight_coverage ⟨n, by omega⟩ (show 128 < n by omega)
  · exact hcounts n h
  · rw [g_prime hp]; decide
  · change n = 169 at h
    rw [h, show g 169 = 2 from g_prime_sq (by decide : Nat.Prime 13)]; decide
  · change n = 242 at h
    rw [h]
    exact (g_twice_prime_sq_le_five (by decide : Nat.Prime 11) (by decide)).trans (by decide)
  · obtain ⟨⟨p, m⟩, hp, heq⟩ := List.any_eq_true.mp h
    have heq' : p * m = n := beq_iff_eq.mp heq
    rw [← heq']
    exact primeCofactorPair_count hp

/--
info: 'Erdos1160.pointwise_le_eight_of_exceptional_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_eight_of_exceptional_counts

end Erdos1160
