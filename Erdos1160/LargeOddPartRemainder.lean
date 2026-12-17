module

public import Erdos1160.LargeNormalSolvableTail
public import Erdos1160.NormalSylowTwoNilpotentActionCover
public import Erdos1160.PrimeCofactorChainTail

/-!
# The remaining large odd-part estimate

Orders that admit successive removal of prime factors exceeding their
cofactors have an unconditional estimate. Among the remaining orders the
classes with a normal solvable odd Hall subgroup or a normal Sylow two
subgroup and a nilpotent odd complement fit the effective 2-group bound.
-/

@[expose] public section

open Finset

namespace Erdos1160

open Classical in
/-- The three counted families use at most three thirty-seconds of the dyadic
count, leaving five thirty-seconds for the remaining classes. -/
theorem large_odd_part_bound_at_of_prime_cofactor_remainder_budget_with {M C m : ℕ}
    (normalTwoClasses : ℕ → FiniteGrp.{0} → Prop)
    (hpower : PowerUpperBound M C) (hm256 : 256 ≤ m) (hM : 56 * M ≤ 55 * m)
    (hbudget : 32 * C ≤ 2 ^ m)
    (hnormalTwoClasses : 32 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (normalTwoClasses (oddPart n)) n) ≤ g (2 ^ m))
    (hother : 32 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n),
      gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
        ¬ normalTwoClasses (oddPart n) G) n) ≤ 5 * g (2 ^ m)) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) := by
  let orders := (Ico 1 (2 ^ m)).filter (fun n => 17 ≤ oddPart n)
  let good (n : ℕ) := ∃ a, PrimeCofactorChain a n
  let normal (n : ℕ) := gWith (HasNormalSolvable (oddPart n)) n
  let normalTwo (n : ℕ) := gWith (normalTwoClasses (oddPart n)) n
  let other (n : ℕ) := gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
    ¬ normalTwoClasses (oddPart n) G) n
  change 4 * ∑ n ∈ orders, g n ≤ g (2 ^ m)
  have hm20 : 20 ≤ m := by omega
  have hchain : 32 * (∑ n ∈ orders with good n, g n) ≤ g (2 ^ m) := by
    refine (Nat.mul_le_mul_left 32 (sum_le_sum_of_subset ?_)).trans
      (mul_sum_prime_cofactor_chain_classes_le m 32 hm20 ?_)
    · intro n hn
      rw [mem_filter, mem_filter] at hn
      exact mem_filter.mpr ⟨hn.1.1, by omega, hn.2⟩
    · exact (show (32 : ℕ) ^ 3 ≤ 2 ^ 20 by decide).trans (Nat.pow_le_pow_right (by decide) hm20)
  have hnormal : 32 * (∑ n ∈ orders, normal n) ≤ g (2 ^ m) :=
    mul_sum_large_normal_solvable_classes_le hpower hm256 hM hbudget
  have hnormalTwo : 32 * (∑ n ∈ orders, normalTwo n) ≤ g (2 ^ m) :=
    hnormalTwoClasses
  have hrest : 32 * (∑ n ∈ orders with ¬ good n, other n) ≤ 5 * g (2 ^ m) := by
    simpa only [orders, good, other, filter_filter] using hother
  have hremaining (n : ℕ) :
      gWith (fun G => ¬ HasNormalSolvable (oddPart n) G) n ≤ normalTwo n + other n := by
    have hcover : classesWith (fun G => ¬ HasNormalSolvable (oddPart n) G) n ⊆
        classesWith (normalTwoClasses (oddPart n)) n ∪
          classesWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
            ¬ normalTwoClasses (oddPart n) G) n := by
      rintro _ ⟨G, ⟨hG, hNotOdd⟩, rfl⟩
      by_cases hTwo : normalTwoClasses (oddPart n) G
      · exact Or.inl ⟨G, ⟨hG, hTwo⟩, rfl⟩
      · exact Or.inr ⟨G, ⟨hG, hNotOdd, hTwo⟩, rfl⟩
    exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
      (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)
  have hsplit :
      (∑ n ∈ orders, g n) ≤ (∑ n ∈ orders with good n, g n) +
        ((∑ n ∈ orders with ¬ good n, normal n) +
          ((∑ n ∈ orders with ¬ good n, normalTwo n) + ∑ n ∈ orders with ¬ good n, other n)) := by
    rw [← sum_filter_add_sum_filter_not orders good g]
    apply Nat.add_le_add_left
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro n _
    rw [g_eq_normal_solvable_add_other (oddPart n) n]
    exact Nat.add_le_add_left (hremaining n) _
  have hsubset : (∑ n ∈ orders with ¬ good n, normal n) ≤ ∑ n ∈ orders, normal n :=
    sum_le_sum_of_subset (filter_subset _ _)
  have hsubsetTwo : (∑ n ∈ orders with ¬ good n, normalTwo n) ≤ ∑ n ∈ orders, normalTwo n :=
    sum_le_sum_of_subset (filter_subset _ _)
  omega

open Classical in
/-- The three counted families use at most three thirty-seconds of the dyadic
count, leaving five thirty-seconds for the remaining classes. -/
theorem large_odd_part_bound_at_of_prime_cofactor_remainder_budget {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm256 : 256 ≤ m) (hM : 56 * M ≤ 55 * m)
    (hbudget : 32 * C ≤ 2 ^ m)
    (hother : 32 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n),
      gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
        ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n) ≤ 5 * g (2 ^ m)) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, g n) ≤ g (2 ^ m) :=
  large_odd_part_bound_at_of_prime_cofactor_remainder_budget_with HasNormalSylowTwoWithNilpotentComplement hpower hm256 hM hbudget
    (mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le hpower hm256 hM hbudget) hother

open Classical in
/-- A uniform remainder budget gives the large odd-part bound at every
exponent above the cutoff. -/
theorem largeOddPartBound_of_prime_cofactor_remainder_budget {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hT : 256 ≤ T) (hM : 56 * M ≤ 55 * T)
    (hbudget : 32 * C ≤ 2 ^ T)
    (hother : ∀ m, T ≤ m →
      32 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n),
        gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
          ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n) ≤
          5 * g (2 ^ m)) :
    LargeOddPartBound T :=
  fun m hm => large_odd_part_bound_at_of_prime_cofactor_remainder_budget hpower
    (hT.trans hm) (by omega) (hbudget.trans (Nat.pow_le_pow_right (by decide) hm)) (hother m hm)

open Classical in
/-- The large odd-part budget follows from the remaining orders and classes
after counting the prime cofactor chains and the two families with a normal Hall subgroup. -/
theorem largeOddPartBound_of_prime_cofactor_remainder {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hT : 256 ≤ T) (hM : 56 * M ≤ 55 * T)
    (hbudget : 32 * C ≤ 2 ^ T)
    (hother : ∀ m, T ≤ m →
      8 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ ¬ (∃ a, PrimeCofactorChain a n),
        gWith (fun G => ¬ HasNormalSolvable (oddPart n) G ∧
          ¬ HasNormalSylowTwoWithNilpotentComplement (oddPart n) G) n) ≤
          g (2 ^ m)) :
    LargeOddPartBound T := by
  apply largeOddPartBound_of_prime_cofactor_remainder_budget hpower hT hM hbudget
  intro m hm
  have h := hother m hm
  omega

/-- info: 'Erdos1160.largeOddPartBound_of_prime_cofactor_remainder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms largeOddPartBound_of_prime_cofactor_remainder

end Erdos1160
