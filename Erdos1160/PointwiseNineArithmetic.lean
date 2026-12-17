module

public import Erdos1160.OrderFiveHundredTwelveLower
public import Erdos1160.OrderSixtyFourCount
public import Erdos1160.PointwiseEight
public import Erdos1160.PrimeCofactor

import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PrimeCubeCount

/-!
# Prime-cofactor comparisons through exponent nine

The Sylow congruences certify the normal prime-order reduction for the
listed prime and cofactor pairs. The square and cube counts cover six more
orders.
-/

@[expose] public section

namespace Erdos1160

/-- Orders remaining after the prime-cofactor comparisons at exponent nine. -/
def pointwiseNineExceptionalOrders : Finset ℕ :=
  {264, 270, 280, 288, 294, 300, 306, 315, 320, 324, 336,
   350, 351, 360, 375, 380, 384, 392, 396, 400, 405, 420,
   432, 441, 448, 450, 480, 484, 486, 495, 500, 504}

private def primeSquareAndCubeOrders : Finset ℕ := {289, 338, 343, 361, 363, 507}

private theorem prime_square_and_cube_count (n : ℕ) (hn : n ∈ primeSquareAndCubeOrders) :
    g n ≤ 5716431 := by
  simp only [primeSquareAndCubeOrders, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with h | h | h | h | h | h
  · rw [h, show g 289 = 2 from g_prime_sq (by decide : Nat.Prime 17)]; decide
  · rw [h]
    exact (g_twice_prime_sq_le_five (by decide : Nat.Prime 13) (by decide)).trans (by decide)
  · rw [h]
    exact (g_prime_cube_le Nat.prime_seven).trans (by decide)
  · rw [h, show g 361 = 2 from g_prime_sq (by decide : Nat.Prime 19)]; decide
  · rw [h]
    exact (g_prime_sq_mul_three_le (by decide : Nat.Prime 11) (by decide)).trans (by decide)
  · rw [h]
    exact (g_prime_sq_mul_three_le (by decide : Nat.Prime 13) (by decide)).trans (by decide)

private theorem small_cofactor_count {m : ℕ} (hm : 0 < m) (h : m ≤ 54 ∨ m = 98) :
    m * g m ≤ 5716431 := by
  rcases h with h | rfl
  · have hg := pointwise_le_eight (m := 6) hm (h.trans (by decide : 54 ≤ 2 ^ 6)) (by decide)
    exact (Nat.mul_le_mul h (hg.trans g_sixty_four_le_1068)).trans (by decide)
  · exact (Nat.mul_le_mul_left 98 (g_twice_prime_sq_le_five Nat.prime_seven (by decide))).trans (by decide)

private def primeCofactorPairs : List (ℕ × ℕ) :=
  [
  (43, 6), (37, 7), (13, 20), (29, 9), (131, 2), (53, 5), (19, 14), (89, 3),
  (67, 4), (17, 16), (13, 21), (137, 2), (11, 25), (23, 12), (139, 2), (31, 9),
  (47, 6), (71, 4), (19, 15), (13, 22), (41, 7), (29, 10), (97, 3), (73, 4),
  (59, 5), (37, 8), (11, 27), (149, 2), (23, 13), (43, 7), (151, 2), (101, 3),
  (19, 16), (61, 5), (11, 28), (103, 3), (31, 10), (13, 24), (157, 2), (79, 4),
  (53, 6), (29, 11), (107, 3), (23, 14), (19, 17), (13, 25), (163, 2), (109, 3),
  (41, 8), (47, 7), (11, 30), (83, 4), (37, 9), (167, 2), (67, 5), (113, 3),
  (17, 20), (31, 11), (19, 18), (43, 8), (23, 15), (173, 2), (29, 12), (11, 32),
  (59, 6), (71, 5), (89, 4), (17, 21), (179, 2), (181, 2), (7, 52), (73, 5),
  (61, 6), (23, 16), (41, 9), (37, 10), (53, 7), (31, 12), (17, 22), (47, 8),
  (29, 13), (7, 54), (127, 3), (191, 2), (11, 35), (193, 2), (43, 9), (97, 4),
  (13, 30), (23, 17), (131, 3), (197, 2), (79, 5), (199, 2), (19, 21), (67, 6),
  (31, 13), (101, 4), (29, 14), (37, 11), (17, 24), (41, 10), (137, 3), (103, 4),
  (59, 7), (23, 18), (83, 5), (13, 32), (139, 3), (19, 22), (211, 2), (47, 9),
  (53, 8), (17, 25), (71, 6), (61, 7), (107, 4), (13, 33), (43, 10), (31, 14),
  (29, 15), (109, 4), (23, 19), (73, 6), (11, 40), (17, 26), (37, 12), (89, 5),
  (223, 2), (149, 3), (41, 11), (113, 4), (151, 3), (227, 2), (13, 35), (19, 24),
  (229, 2), (17, 27), (23, 20), (11, 42), (29, 16), (31, 15), (233, 2), (13, 36),
  (67, 7), (47, 10), (157, 3), (59, 8), (43, 11), (79, 6), (19, 25), (17, 28),
  (53, 9), (239, 2), (37, 13), (241, 2), (23, 21), (97, 5), (61, 8), (163, 3),
  (5, 98), (41, 12), (29, 17), (19, 26), (31, 16), (71, 7), (83, 6), (167, 3),
  (251, 2), (101, 5), (23, 22), (127, 4), (17, 30), (73, 7)
  ]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem primeCofactorPairs_valid : ∀ x ∈ primeCofactorPairs,
    x.1.Prime ∧ 0 < x.2 ∧ x.1.Coprime x.2 ∧ (x.2 ≤ 54 ∨ x.2 = 98) ∧
    (∀ d : Fin (x.2 + 1), (d : ℕ) ∣ x.2 → (d : ℕ) ≡ 1 [MOD x.1] → (d : ℕ) = 1) := by
  decide +kernel

private theorem primeCofactorPair_count {p m : ℕ} (h : (p, m) ∈ primeCofactorPairs) :
    g (p * m) ≤ 5716431 := by
  obtain ⟨hp, hm, hcop, hsmall, hsylow⟩ := primeCofactorPairs_valid (p, m) h
  have hsplit := g_prime_mul_le_of_unique_sylow_count hp hcop fun d hd hc =>
    hsylow ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd hc
  exact hsplit.trans (small_cofactor_count hm hsmall)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem order_nine_coverage (n : Fin 512) (hn : 256 < n.val) :
    n.val ∈ pointwiseNineExceptionalOrders ∨ n.val.Prime ∨
      n.val ∈ primeSquareAndCubeOrders ∨
        primeCofactorPairs.any (fun x => x.1 * x.2 == n.val) = true := by
  have h : ∀ n : Fin 512, 256 < n.val →
      n.val ∈ pointwiseNineExceptionalOrders ∨ n.val.Prime ∨
        n.val ∈ primeSquareAndCubeOrders ∨
          primeCofactorPairs.any (fun x => x.1 * x.2 == n.val) = true := by
    decide +kernel
  exact h n hn

/-- The exceptional counts suffice for the pointwise comparison through exponent nine. -/
theorem pointwise_le_nine_of_exceptional_counts
    (hcounts : ∀ n ∈ pointwiseNineExceptionalOrders, g n ≤ 5716431)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : m ≤ 9) : g n ≤ g (2 ^ m) := by
  by_cases h8 : m ≤ 8
  · exact pointwise_le_eight hn hnm h8
  have h9 : m = 9 := by omega
  subst m
  change n ≤ 512 at hnm
  change g n ≤ g 512
  by_cases hn256 : n ≤ 256
  · exact (pointwise_le_eight (m := 8) hn hn256 (by decide)).trans
      (g_pow_mono (r := 8) (s := 9) (by decide))
  by_cases hn512 : n = 512
  · rw [hn512]
  apply le_trans _ Higman.g_five_hundred_twelve_lower
  obtain h | hp | h | h := order_nine_coverage ⟨n, by omega⟩ (show 256 < n by omega)
  · exact hcounts n h
  · rw [g_prime hp]; decide
  · exact prime_square_and_cube_count n h
  · obtain ⟨⟨p, m⟩, hp, heq⟩ := List.any_eq_true.mp h
    have heq' : p * m = n := beq_iff_eq.mp heq
    rw [← heq']
    exact primeCofactorPair_count hp

/--
info: 'Erdos1160.pointwise_le_nine_of_exceptional_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pointwise_le_nine_of_exceptional_counts

end Erdos1160
