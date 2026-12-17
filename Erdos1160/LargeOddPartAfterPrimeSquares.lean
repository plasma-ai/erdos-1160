module

public import Erdos1160.LargeOddPartAfterEvenPrimes
public import Erdos1160.SolvablePrimeSquareCount

import all Erdos1160.LargePrimeDihedralTailBudget

@[expose] public section

open Finset

namespace Erdos1160

/-- The odd part of the order is the square of a prime. -/
def PrimeSquareOddPartOrder (n : ℕ) : Prop :=
  ∃ p, p.Prime ∧ oddPart n = p ^ 2

private theorem mul_even_prime_residual_order_count_le {M C L n m : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 1 ≤ n) (hnm : n < 2 ^ m)
    (hlarge : 17 ≤ oddPart n) (hp : EvenPrimeOddPartOrder n) :
    L * 2 ^ m * gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
      ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n ≤ g (2 ^ m) := by
  let p := oddPart n
  let k := n.factorization 2 - 1
  let f (q : ℕ) := if oddPart q % 4 = 3 then
    gWith (fun G => ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart q) G) q
    else gWith (SolvablePrimeResidual (oddPart q)) q
  have hpprime : p.Prime := hp.1
  have hp2 : p ≠ 2 := by dsimp [p]; omega
  have ha := Nat.prime_two.factorization_pos_of_dvd (by omega : n ≠ 0) hp.2
  have horder : 2 ^ (k + 1) * p = n := by
    rw [show k + 1 = n.factorization 2 by dsimp [k]; omega]
    exact two_pow_mul_oddPart n
  have hodd : oddPart (2 ^ (k + 1) * p) = p := by
    rw [oddPart, Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two
      (hpprime.odd_of_ne_two hp2).not_two_dvd_nat]
  have hcount : f (2 ^ (k + 1) * p) ≤ 2 ^ (k ^ 2 + 4 * k + 2) * g (2 ^ k) := by
    by_cases h4 : p % 4 = 3
    · simpa only [f, hodd, ite_eq_left h4] using
        gWith_nonnormal_two_prime_three_mod_four_le k p hpprime h4
    · simp only [f, hodd, ite_eq_right h4]
      exact (gWith_solvablePrimeResidual_le k p hpprime hp2).trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have hc := mul_prime_dihedral_order_count_le (f := f) hpower hm hM
    hbudget hlarge (horder.symm ▸ hnm) hcount
  rw [horder] at hc
  refine (Nat.mul_le_mul_left _ ?_).trans hc
  by_cases h4 : p % 4 = 3
  · change _ ≤ if p % 4 = 3 then _ else _
    simp only [ite_eq_left h4]
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, _, hTwo⟩
    exact ⟨hG, hTwo⟩
  · change _ ≤ if p % 4 = 3 then _ else _
    simp only [ite_eq_right h4]
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro G ⟨hG, hrem⟩
    have hsolv := isSolvable_of_card_two_pow_mul_prime hpprime hp2
      (hG.trans horder.symm)
    exact ⟨hG, hsolv, hrem⟩

open Classical in
/-- The large odd-part estimate at one exponent after counting all even prime
odd parts and all solvable prime-square odd parts. -/
def PrimeSquareLargeOddPartRemainderAt (m : ℕ) : Prop :=
  8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧
    ¬ (∃ a, PrimeCofactorChain a n) ∧ ¬ EvenPrimeOddPartOrder n,
    gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
      ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G ∧
      ¬ HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n) G ∧
      (PrimeSquareOddPartOrder n → ¬ Group.IsSolvable G)) n) ≤ g (2 ^ m)

/-- The prime-square remainder at every exponent above the cutoff. -/
def PrimeSquareLargeOddPartRemainderBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m → PrimeSquareLargeOddPartRemainderAt m

open Classical in
private theorem large_odd_part_bound_at_of_prime_square_order_counts {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m)
    (hbudget : 64 * C ≤ 2 ^ m)
    (hsquare : ∀ a p : ℕ, p.Prime → 5 ≤ p → 2 ^ a * p ^ 2 < 2 ^ m →
      64 * 2 ^ m * gWith (SolvablePrimeSquareResidual p) (2 ^ a * p ^ 2) ≤ g (2 ^ m))
    (hother : PrimeSquareLargeOddPartRemainderAt m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  apply large_odd_part_bound_at_of_prime_cofactor_remainder_budget hpower hm hM (by omega)
  let orders := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n)
  let remaining (n : ℕ) := fun G => ¬ HasNormalSolvable (oddPart n) G ∧
    ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G
  let abelianKernel (n : ℕ) := HasAbelianOddKernelNormalSylowTwoPrimePowerQuotient (oddPart n)
  let square (n : ℕ) := fun G => remaining n G ∧ ¬ abelianKernel n G ∧
    (PrimeSquareOddPartOrder n ∧ Group.IsSolvable G)
  let pending (n : ℕ) := fun G => remaining n G ∧ ¬ abelianKernel n G ∧
    (PrimeSquareOddPartOrder n → ¬ Group.IsSolvable G)
  let closed (n : ℕ) := if EvenPrimeOddPartOrder n then gWith (remaining n) n else gWith (square n) n
  let otherOrders := orders.filter (fun n => ¬ EvenPrimeOddPartOrder n)
  let closedCount := ∑ n ∈ orders, closed n
  let kernelCount := ∑ n ∈ otherOrders, gWith (abelianKernel n) n
  let pendingCount := ∑ n ∈ otherOrders, gWith (pending n) n
  have hclosed : 64 * closedCount ≤ g (2 ^ m) := by
    have hc : orders.card ≤ 2 ^ m :=
      (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
    apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
    calc
      _ = ∑ n ∈ orders, 64 * 2 ^ m * closed n := by dsimp [closedCount]; rw [← mul_sum]; ring
      _ ≤ ∑ _n ∈ orders, g (2 ^ m) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hi, hlarge, _⟩ := mem_filter.mp hn
        obtain ⟨hn1, hnm⟩ := mem_Ico.mp hi
        by_cases hp : EvenPrimeOddPartOrder n
        · simp only [closed, ite_eq_left hp]
          exact mul_even_prime_residual_order_count_le hpower hm hM hbudget hn1 hnm hlarge hp
        · simp only [closed, ite_eq_right hp]
          by_cases hs : PrimeSquareOddPartOrder n
          · obtain ⟨p, hp, hs⟩ := hs
            have hp5 : 5 ≤ p := by
              by_contra! hp5
              have hle : p ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left (by omega) 2
              omega
            have heq : 2 ^ n.factorization 2 * p ^ 2 = n := hs ▸ two_pow_mul_oddPart n
            have hmono : gWith (square n) n ≤ gWith (SolvablePrimeSquareResidual p) n := by
              apply Set.ncard_le_ncard _ (classesWith_finite _ _)
              apply Set.image_mono
              rintro G ⟨hG, hrem, _, _, hsolv⟩
              change ¬ HasNormalSolvable (oddPart n) G ∧
                ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G at hrem
              rw [hs] at hrem
              exact ⟨hG, hsolv, hrem⟩
            apply (Nat.mul_le_mul_left _ hmono).trans
            rw [← heq]
            exact hsquare (n.factorization 2) p hp hp5 (heq.symm ▸ hnm)
          · have hzero : gWith (square n) n = 0 := by
              have hset : {G : FiniteGrp.{0} | Nat.card G = n ∧ square n G} = ∅ := by
                apply Set.eq_empty_iff_forall_notMem.mpr
                rintro G ⟨_, _, _, hs', _⟩
                exact hs hs'
              rw [gWith, hset, Set.image_empty, Set.ncard_empty]
            rw [hzero, mul_zero]
            exact Nat.zero_le _
      _ = orders.card * g (2 ^ m) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hc
  have hkernel : 64 * kernelCount ≤ g (2 ^ m) := by
    have hsub : otherOrders ⊆ (Ico 1 (2 ^ m)).filter (fun n => 17 ≤ oddPart n) := by
      intro n hn
      obtain ⟨hord, _⟩ := mem_filter.mp hn
      obtain ⟨hIco, hlarge, _⟩ := mem_filter.mp hord
      exact mem_filter.mpr ⟨hIco, hlarge⟩
    exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)).trans
      (mul_sum_large_abelianOddKernel_normalSylowTwoPrimePowerQuotient_classes_le hpower
        hm hM hbudget)
  have hpending : 8 * pendingCount ≤ g (2 ^ m) := by
    simpa only [pendingCount, otherOrders, orders, pending, remaining, abelianKernel,
      filter_filter, and_assoc, PrimeSquareLargeOddPartRemainderAt] using hother
  have hsplit (n : ℕ) : gWith (remaining n) n ≤ closed n +
        (if ¬ EvenPrimeOddPartOrder n then gWith (abelianKernel n) n else 0) +
        (if ¬ EvenPrimeOddPartOrder n then gWith (pending n) n else 0) := by
    by_cases hp : EvenPrimeOddPartOrder n
    · simp [closed, hp]
    simp only [closed, ite_eq_right hp, ite_eq_left hp]
    have hcover : classesWith (remaining n) n ⊆
        (classesWith (square n) n ∪ classesWith (abelianKernel n) n) ∪ classesWith (pending n) n := by
      rintro _ ⟨G, ⟨hG, hrem⟩, rfl⟩
      by_cases hk : abelianKernel n G
      · exact Or.inl (Or.inr ⟨G, ⟨hG, hk⟩, rfl⟩)
      by_cases hs : PrimeSquareOddPartOrder n ∧ Group.IsSolvable G
      · exact Or.inl (Or.inl ⟨G, ⟨hG, hrem, hk, hs⟩, rfl⟩)
      exact Or.inr ⟨G, ⟨hG, hrem, hk, fun ho hv => hs ⟨ho, hv⟩⟩, rfl⟩
    have hs := (classesWith_finite (square n) n).union (classesWith_finite (abelianKernel n) n)
    exact (Set.ncard_le_ncard hcover (hs.union (classesWith_finite (pending n) n))).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _))
  have hsum : (∑ n ∈ orders, gWith (remaining n) n) ≤ closedCount + kernelCount + pendingCount := by
    calc
      _ ≤ ∑ n ∈ orders, (closed n +
          (if ¬ EvenPrimeOddPartOrder n then gWith (abelianKernel n) n else 0) +
          (if ¬ EvenPrimeOddPartOrder n then gWith (pending n) n else 0)) :=
        sum_le_sum fun n _ => hsplit n
      _ = _ := by simp only [closedCount, kernelCount, pendingCount, otherOrders, sum_filter, sum_add_distrib]
  change 32 * (∑ n ∈ orders, gWith (remaining n) n) ≤ 5 * g (2 ^ m)
  omega

/-- The prime and solvable prime-square counts share one allowance by
using the corresponding bound at each order. -/
theorem largeOddPartBound_of_prime_square_remainder {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hT : 515 ≤ T) (hM : 25 * M ≤ 18 * T)
    (hbudget : 64 * C ≤ 2 ^ T) (hother : PrimeSquareLargeOddPartRemainderBound T) :
    LargeOddPartBound T := by
  intro m hm
  have hbudget' := hbudget.trans (Nat.pow_le_pow_right (by decide) hm)
  exact large_odd_part_bound_at_of_prime_square_order_counts hpower (by omega) (by omega)
    hbudget' (fun _ _ hp hp5 hn =>
      mul_solvable_prime_square_order_count_le hpower (by omega) (by omega) hbudget' hp hp5 hn)
    (hother m hm)

open Classical in
/-- At one exponent from 256, the square remainder suffices when the
binary power bound starts early enough. -/
theorem large_odd_part_bound_at_of_prime_square_remainder_from_256 {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m) (hother : PrimeSquareLargeOddPartRemainderAt m) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  apply large_odd_part_bound_at_of_prime_square_order_counts hpower hm (by omega) hbudget _ hother
  intro a p hp hp5 hn
  exact mul_prime_square_order_count_le_from_256 hpower hm hM hbudget hp5 hn
    (gWith_solvable_prime_square_residual_le a p hp (by omega))

/-- From exponent 256, the square remainder gives the uniform large
odd-part bound when the binary power bound starts early enough. -/
theorem largeOddPartBound_of_prime_square_remainder_from_256 {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hT : 256 ≤ T) (hM : 10 * M ≤ 7 * T)
    (hbudget : 64 * C ≤ 2 ^ T) (hother : PrimeSquareLargeOddPartRemainderBound T) :
    LargeOddPartBound T :=
  fun m hm => large_odd_part_bound_at_of_prime_square_remainder_from_256 hpower
    (hT.trans hm) (by omega) (hbudget.trans (Nat.pow_le_pow_right (by decide) hm)) (hother m hm)

end Erdos1160

/-- info: 'Erdos1160.largeOddPartBound_of_prime_square_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.largeOddPartBound_of_prime_square_remainder

/-- info: 'Erdos1160.large_odd_part_bound_at_of_prime_square_remainder_from_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.large_odd_part_bound_at_of_prime_square_remainder_from_256
