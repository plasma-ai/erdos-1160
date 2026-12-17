module

public import Erdos1160.CumulativeFiniteResidualCounts
public import Erdos1160.External.Burnside.Burnside

@[expose] public section

open Finset

namespace Erdos1160

/-- A finite group whose order has prime-square odd part is solvable. -/
theorem isSolvable_of_prime_square_odd_part_order {G : Type*} [Group G] [Finite G]
    {n : ℕ} (hG : Nat.card G = n) (h : PrimeSquareOddPartOrder n) : Group.IsSolvable G := by
  obtain ⟨p, hp, hodd⟩ := h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact p.Prime := ⟨hp⟩
  have hshape : 2 ^ n.factorization 2 * p ^ 2 = n := hodd ▸ two_pow_mul_oddPart n
  exact burnside_solvable (hG.trans hshape.symm)

open Classical in
/-- The large odd-part estimate after counting all even prime odd parts
and all prime-square odd parts. -/
def LargeOddPartRemainderAfterPrimeSquaresAt (m : ℕ) : Prop :=
  8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧
    ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ EvenPrimeOddPartOrder n ∧ ¬ PrimeSquareOddPartOrder n,
    gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
      ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G ∧
      ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G) n) ≤ g (2 ^ m)

/-- The remainder after prime squares at every exponent above the cutoff. -/
def LargeOddPartRemainderAfterPrimeSquaresBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m → LargeOddPartRemainderAfterPrimeSquaresAt m

open Classical in
/-- There are no nonsolvable classes left at a prime-square odd-part order. -/
theorem primeSquareLargeOddPartRemainderAt_of_after_prime_squares {m : ℕ}
    (h : LargeOddPartRemainderAfterPrimeSquaresAt m) : PrimeSquareLargeOddPartRemainderAt m := by
  let orders := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧
    ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ EvenPrimeOddPartOrder n
  let R (n : ℕ) := fun G => ¬ HasNormalSolvable (oddPart n) G ∧
    ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G ∧
    ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G
  let P (n : ℕ) := fun G => R n G ∧ (PrimeSquareOddPartOrder n → ¬ Group.IsSolvable G)
  have hsum : (∑ n ∈ orders, gWith (P n) n) =
      ∑ n ∈ orders with ¬ PrimeSquareOddPartOrder n, gWith (R n) n := by
    rw [sum_filter (s := orders) (fun n => ¬ PrimeSquareOddPartOrder n)]
    apply sum_congr rfl
    intro n _
    by_cases hs : PrimeSquareOddPartOrder n
    · rw [ite_eq_right (not_not.mpr hs)]
      have hset : {G : FiniteGrp.{0} | Nat.card G = n ∧ P n G} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro G ⟨hcard, _, hno⟩
        exact hno hs (isSolvable_of_prime_square_odd_part_order hcard hs)
      rw [gWith, hset, Set.image_empty, Set.ncard_empty]
    · rw [ite_eq_left hs]
      simp [P, hs]
  have hbudget : 8 * (∑ n ∈ orders, gWith (P n) n) ≤ g (2 ^ m) := by
    rw [hsum]
    simpa only [LargeOddPartRemainderAfterPrimeSquaresAt, orders, R, filter_filter, and_assoc] using h
  simpa only [PrimeSquareLargeOddPartRemainderAt, orders, P, R, and_assoc] using hbudget

/-- At any exponent from 256, the cumulative comparison needs no large
odd-part counts at prime-square odd-part orders. -/
theorem cumulative_at_of_powerUpperBound_56_and_remainder_after_prime_squares {m : ℕ}
    (hpower : PowerUpperBound 56 16) (hm : 256 ≤ m)
    (hlarge : LargeOddPartRemainderAfterPrimeSquaresAt m) :
    ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  cumulative_at_of_powerUpperBound_56_and_prime_square_remainder hpower hm
    (primeSquareLargeOddPartRemainderAt_of_after_prime_squares hlarge)

/-- The finite comparison through exponent 330 omits the prime-square
odd-part slice from its large odd-part remainder. -/
theorem finiteCumulative_331_of_remainder_after_prime_squares_from_256 {C : ℕ}
    (hearly : FiniteCumulative 49) (hpower : PowerUpperBound 257 C) (hC : C ≤ 16)
    (hU : TwoGroupCountsBelow 256) (hpowers : OddPrimePowerHigmanBound) (hodd : MixedOddOrderCountBound)
    (hmixed : FiniteMixedEvenUncoveredBefore 256)
    (hlarge : ∀ m, 256 ≤ m → m < 331 → LargeOddPartRemainderAfterPrimeSquaresAt m) :
    FiniteCumulative 331 :=
  finiteCumulative_331_of_prime_square_remainder_from_256 hearly hpower hC hU hpowers hodd hmixed
    (fun m hm hm331 => primeSquareLargeOddPartRemainderAt_of_after_prime_squares (hlarge m hm hm331))

/-- The strict cumulative comparison with all prime-square odd-part orders
already counted from exponent 256. -/
theorem erdos_1160_sum_from_seven_of_remainder_after_prime_squares_from_256 (hhorn : HornCounts)
    (hternary : TernaryPowerCountRemainder) (hodd : MixedOddOrderCountBound)
    (hmid : MiddleCountBounds) (hU : TwoGroupCountsBelow 256)
    (hmixed : FiniteMixedEvenUncoveredBefore 256) (hrank : NonabelianMiddleRankPowerBound 257 9)
    (hlarge : LargeOddPartRemainderAfterPrimeSquaresBound 256) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_prime_square_remainder_from_256 hhorn hternary hodd hmid hU hmixed hrank
    (fun m hm => primeSquareLargeOddPartRemainderAt_of_after_prime_squares (hlarge m hm))

/-- The first three comparisons and the residual counts give the strict
cumulative comparison with all prime-square odd parts counted from any
cutoff between 256 and 331. -/
theorem erdos_1160_sum_from_seven_of_first_three_and_remainder_after_prime_squares {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 9 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hmid : MiddleCountBounds)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : LargeOddPartRemainderAfterPrimeSquaresBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_first_three_and_prime_square_remainder hT hT' hsmall hodd hmid hU hmixed hrank
    (fun m hm => primeSquareLargeOddPartRemainderAt_of_after_prime_squares (hlarge m hm))

/-- Strict comparisons through exponent 48 and the remaining counts give
the cumulative comparison with all prime-square odd parts counted. -/
theorem erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_prime_squares {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : LargeOddPartRemainderAfterPrimeSquaresBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_finite_prefix_and_prime_square_remainder hT hT' hsmall hodd hearly
    hU hmixed hrank (fun m hm => primeSquareLargeOddPartRemainderAt_of_after_prime_squares (hlarge m hm))

end Erdos1160

/-- info: 'Erdos1160.isSolvable_of_prime_square_odd_part_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_prime_square_odd_part_order

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_remainder_after_prime_squares_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_remainder_after_prime_squares_from_256

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_first_three_and_remainder_after_prime_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_first_three_and_remainder_after_prime_squares

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_prime_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_prime_squares
