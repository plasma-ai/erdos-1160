module

public import Erdos1160.PrimeCubeResidualCount
public import Erdos1160.PrimeSquareRemainderRemoval

import all Erdos1160.CumulativeFiniteResidualCounts
import all Erdos1160.LargeOddPartAfterPrimeSquares

@[expose] public section

open Finset

namespace Erdos1160

/-- The odd part is the cube of a prime at least five. -/
def PrimeCubeOddPartOrder (n : ℕ) : Prop :=
  ∃ p, p.Prime ∧ 5 ≤ p ∧ oddPart n = p ^ 3

open Classical in
/-- The large odd-part remainder after the prime, square, and cube counts
and a further family of orders. -/
def LargeOddPartRemainderAfterPrimeCubesWithAt (normalTwoClasses : ℕ → FiniteGrp.{0} → Prop)
    (extra : ℕ → Prop) (m : ℕ) : Prop :=
  8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧
    ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ EvenPrimeOddPartOrder n ∧
    ¬ PrimeSquareOddPartOrder n ∧ ¬ PrimeCubeOddPartOrder n ∧ ¬ extra n,
    gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
      ¬ normalTwoClasses (oddPart n) G ∧
      ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G) n) ≤ g (2 ^ m)

open Classical in
/-- The large odd-part remainder after the prime, square, and cube counts
and a further family of orders. -/
def LargeOddPartRemainderAfterPrimeCubesAndAt (extra : ℕ → Prop) (m : ℕ) : Prop :=
  8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧
    ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ EvenPrimeOddPartOrder n ∧
    ¬ PrimeSquareOddPartOrder n ∧ ¬ PrimeCubeOddPartOrder n ∧ ¬ extra n,
    gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
      ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G ∧
      ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G) n) ≤ g (2 ^ m)

open Classical in
/-- The large odd-part estimate after counting even prime parts, prime
squares, and prime cubes with prime at least five. -/
def LargeOddPartRemainderAfterPrimeCubesAt (m : ℕ) : Prop :=
  8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧
    ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ EvenPrimeOddPartOrder n ∧
    ¬ PrimeSquareOddPartOrder n ∧ ¬ PrimeCubeOddPartOrder n,
    gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
      ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G ∧
      ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G) n) ≤ g (2 ^ m)

/-- The remainder after prime cubes at every exponent above the cutoff. -/
def LargeOddPartRemainderAfterPrimeCubesBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m → LargeOddPartRemainderAfterPrimeCubesAt m

open Classical in
/-- The prime, square, and cube orders share one allowance. -/
theorem large_odd_part_bound_at_of_remainder_after_prime_cubes_with {M C m : ℕ}
    (normalTwoClasses : ℕ → FiniteGrp.{0} → Prop)
    (hsub : ∀ b G, HasNormalSylowTwoWithNilpotentComplement b G → normalTwoClasses b G)
    (extra : ℕ → Prop)
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m)
    (hnormalTwoClasses : 32 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (normalTwoClasses (oddPart n)) n) ≤ g (2 ^ m))
    (hextra : ∀ n, 1 ≤ n → n < 2 ^ m → extra n →
      64 * 2 ^ m * gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
        ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n ≤ g (2 ^ m))
    (hother : LargeOddPartRemainderAfterPrimeCubesWithAt normalTwoClasses extra m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  have hM' : 56 * M ≤ 55 * m := by omega
  apply large_odd_part_bound_at_of_prime_cofactor_remainder_budget_with normalTwoClasses
    hpower hm hM' (by omega) hnormalTwoClasses
  let orders := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n)
  let covered (n : ℕ) := EvenPrimeOddPartOrder n ∨ PrimeSquareOddPartOrder n ∨
    PrimeCubeOddPartOrder n ∨ extra n
  let remaining (n : ℕ) := fun G => ¬ HasNormalSolvable (oddPart n) G ∧
    ¬ normalTwoClasses (oddPart n) G
  let remainingOld (n : ℕ) := fun G => ¬ HasNormalSolvable (oddPart n) G ∧
    ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G
  let abelianKernel (n : ℕ) := HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n)
  let pending (n : ℕ) := fun G => remaining n G ∧ ¬ abelianKernel n G
  let closedOrders := orders.filter covered
  let otherOrders := orders.filter (fun n => ¬ covered n)
  let closedCount := ∑ n ∈ closedOrders, gWith (remaining n) n
  let kernelCount := ∑ n ∈ otherOrders, gWith (abelianKernel n) n
  let pendingCount := ∑ n ∈ otherOrders, gWith (pending n) n
  have hmono (n : ℕ) : gWith (remaining n) n ≤ gWith (remainingOld n) n := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, hodd, htwo⟩
    exact ⟨hG, hodd, fun hnil => htwo (hsub (oddPart n) G hnil)⟩
  have hclosed : 64 * closedCount ≤ g (2 ^ m) := by
    have hc : closedOrders.card ≤ 2 ^ m :=
      (card_filter_le _ _).trans ((card_filter_le _ _).trans (by
        rw [Nat.card_Ico]
        exact Nat.sub_le _ _))
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
    calc
      _ = ∑ n ∈ closedOrders, 64 * 2 ^ m * gWith (remaining n) n := by
        dsimp only [closedCount]
        rw [← mul_sum]
        ring
      _ ≤ ∑ _n ∈ closedOrders, g (2 ^ m) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hord, hcovered⟩ := mem_filter.mp hn
        obtain ⟨hi, hlarge, _⟩ := mem_filter.mp hord
        obtain ⟨hn1, hnm⟩ := mem_Ico.mp hi
        apply (Nat.mul_le_mul_left _ (hmono n)).trans
        rcases hcovered with hprime | hsquare | hcube | he
        · exact mul_even_prime_residual_order_count_le hpower hm hM' hbudget hn1 hnm hlarge hprime
        · obtain ⟨p, hp, hs⟩ := hsquare
          have hp5 : 5 ≤ p := by
            by_contra! hp5
            have hle : p ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
            omega
          have heq : 2 ^ n.factorization 2 * p ^ 2 = n := hs ▸ two_pow_mul_oddPart n
          have hmono : gWith (remainingOld n) n ≤ gWith (SolvablePrimeSquareResidual p) n := by
            apply Set.ncard_le_ncard _ (classesWith_finite _ _)
            apply Set.image_mono
            rintro G ⟨hG, hodd, htwo⟩
            exact ⟨hG, isSolvable_of_prime_square_odd_part_order hG ⟨p, hp, hs⟩,
              hs ▸ hodd, hs ▸ htwo⟩
          apply (Nat.mul_le_mul_left _ hmono).trans
          rw [← heq]
          exact mul_prime_square_order_count_le_from_256 hpower hm hM hbudget hp5
            (heq.symm ▸ hnm) (gWith_solvable_prime_square_residual_le _ p hp (by omega))
        · obtain ⟨p, hp, hp5, hs⟩ := hcube
          have heq : 2 ^ n.factorization 2 * p ^ 3 = n := hs ▸ two_pow_mul_oddPart n
          have hmono : gWith (remainingOld n) n ≤ gWith (PrimeCubeResidual p) n := by
            apply Set.ncard_le_ncard _ (classesWith_finite _ _)
            apply Set.image_mono
            rintro G ⟨hG, hodd, htwo⟩
            exact ⟨hG, hs ▸ hodd, hs ▸ htwo⟩
          apply (Nat.mul_le_mul_left _ hmono).trans
          rw [← heq]
          exact mul_prime_cube_residual_order_count_le hpower hm hM hbudget hp hp5 (heq.symm ▸ hnm)
        · exact hextra n hn1 hnm he
      _ = closedOrders.card * g (2 ^ m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  have hkernel : 64 * kernelCount ≤ g (2 ^ m) := by
    have hsub : otherOrders ⊆ (Ico 1 (2 ^ m)).filter (fun n => 17 ≤ oddPart n) := by
      intro n hn
      obtain ⟨hord, _⟩ := mem_filter.mp hn
      obtain ⟨hIco, hlarge, _⟩ := mem_filter.mp hord
      exact mem_filter.mpr ⟨hIco, hlarge⟩
    exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)).trans
      (mul_sum_large_abelianOddKernel_normalSylowTwoPrimePowerQuotient_classes_le hpower hm hM' hbudget)
  have hpending : 8 * pendingCount ≤ g (2 ^ m) := by
    simpa only [pendingCount, otherOrders, orders, pending, remaining, abelianKernel,
      covered, filter_filter, not_or, and_assoc, LargeOddPartRemainderAfterPrimeCubesWithAt] using hother
  have hsplit (n : ℕ) : gWith (remaining n) n ≤ gWith (abelianKernel n) n + gWith (pending n) n := by
    have hcover : classesWith (remaining n) n ⊆
        classesWith (abelianKernel n) n ∪ classesWith (pending n) n := by
      rintro _ ⟨G, ⟨hG, hrem⟩, rfl⟩
      by_cases hk : abelianKernel n G
      · exact Or.inl ⟨G, ⟨hG, hk⟩, rfl⟩
      · exact Or.inr ⟨G, ⟨hG, hrem, hk⟩, rfl⟩
    exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
      (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)
  have hsum : (∑ n ∈ orders, gWith (remaining n) n) ≤ closedCount + (kernelCount + pendingCount) := by
    rw [← sum_filter_add_sum_filter_not orders covered (fun n => gWith (remaining n) n)]
    apply Nat.add_le_add_left
    rw [← sum_add_distrib]
    exact sum_le_sum (fun n _ => hsplit n)
  change 32 * (∑ n ∈ orders, gWith (remaining n) n) ≤ 5 * g (2 ^ m)
  omega

open Classical in
/-- The prime, square, and cube orders share one allowance. -/
theorem large_odd_part_bound_at_of_remainder_after_prime_cubes_and {M C m : ℕ}
    (extra : ℕ → Prop)
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m)
    (hextra : ∀ n, 1 ≤ n → n < 2 ^ m → extra n →
      64 * 2 ^ m * gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
        ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n ≤ g (2 ^ m))
    (hother : LargeOddPartRemainderAfterPrimeCubesAndAt extra m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  apply large_odd_part_bound_at_of_remainder_after_prime_cubes_with HasNormalSylowTwoWithNilpotentComplement (fun _ _ h => h)
    extra hpower hm hM hbudget
    (mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le hpower hm (by omega) (by omega)) hextra
  simpa only [LargeOddPartRemainderAfterPrimeCubesAndAt, LargeOddPartRemainderAfterPrimeCubesWithAt] using hother

open Classical in
/-- The prime, square, and cube orders share one allowance. -/
theorem large_odd_part_bound_at_of_remainder_after_prime_cubes {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m) (hother : LargeOddPartRemainderAfterPrimeCubesAt m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  apply large_odd_part_bound_at_of_remainder_after_prime_cubes_and (fun _ => False) hpower hm hM hbudget
    (fun _ _ _ h => h.elim)
  simpa only [LargeOddPartRemainderAfterPrimeCubesAndAt, LargeOddPartRemainderAfterPrimeCubesAt,
    not_false_eq_true, and_true] using hother

/-- The count through prime-cube odd parts gives the large odd-part bound
at every exponent above the cutoff. -/
theorem largeOddPartBound_of_remainder_after_prime_cubes {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hT : 256 ≤ T) (hM : 10 * M ≤ 7 * T)
    (hbudget : 64 * C ≤ 2 ^ T) (hother : LargeOddPartRemainderAfterPrimeCubesBound T) :
    LargeOddPartBound T :=
  fun m hm => large_odd_part_bound_at_of_remainder_after_prime_cubes hpower
    (hT.trans hm) (by omega) (hbudget.trans (Nat.pow_le_pow_right (by decide) hm)) (hother m hm)

/-- The first three comparisons and the residual counts give the strict
cumulative comparison with the prime cubes counted above the cutoff. -/
theorem erdos_1160_sum_from_seven_of_first_three_and_remainder_after_prime_cubes {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 9 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hmid : MiddleCountBounds)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : LargeOddPartRemainderAfterPrimeCubesBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) := by
  refine erdos_1160_sum_from_seven_of_early_and_uncovered_finite_residual_counts_and_tail hT hT' ?_
    hodd hmid hU hmixed hrank ?_
  · intro m hm7 hm10
    by_cases hm9 : m ≤ 9
    · exact hsmall m hm7 hm9
    obtain rfl : m = 10 := by omega
    exact cumulative_ten_of_next_upper_subtotal (hmid.hornUpperSubtotal.trans (by decide))
  · intro hpower hbudget
    exact largeOddPartBound_of_remainder_after_prime_cubes hpower hT (by omega) hbudget hlarge

/-- Strict comparisons through exponent 48 and the residual counts give
the cumulative comparison with prime cubes counted above the cutoff. -/
theorem erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_prime_cubes {T : ℕ}
    (hT : 256 ≤ T) (hT' : T ≤ 331)
    (hsmall : ∀ m, 7 ≤ m → m ≤ 10 → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m))
    (hodd : FiniteNonsolvableOddCountBound (T - 1)) (hearly : FiniteCumulative 49)
    (hU : TwoGroupCountsBelow 256) (hmixed : FiniteMixedEvenUncoveredBefore T)
    (hrank : NonabelianMiddleRankPowerBound 257 9) (hlarge : LargeOddPartRemainderAfterPrimeCubesBound T) :
    ∀ m, 7 ≤ m → ∑ n ∈ Ico 1 (2 ^ m), g n < g (2 ^ m) :=
  erdos_1160_sum_from_seven_of_finite_prefix_and_uncovered_counts_and_tail hT hT' hsmall hodd
    hearly hU hmixed hrank (fun hpower hbudget =>
      largeOddPartBound_of_remainder_after_prime_cubes hpower hT (by omega) hbudget hlarge)

end Erdos1160

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_first_three_and_remainder_after_prime_cubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_first_three_and_remainder_after_prime_cubes

/-- info: 'Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_prime_cubes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.erdos_1160_sum_from_seven_of_finite_prefix_and_remainder_after_prime_cubes
