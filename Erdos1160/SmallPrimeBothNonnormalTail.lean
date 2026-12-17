module

public import Erdos1160.SmallPrimeNormalTwoTail
public import Erdos1160.SmallPrimeOddPartTail

/-!
# The small odd-prime tail for groups with neither Sylow subgroup normal
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

open Classical in
/-- The small odd-prime classes outside the two normal Sylow families. -/
def SmallPrimeBothNonnormalBound (T : ℕ) : Prop :=
  ∀ m, T ≤ m →
    32 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ),
      gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) ∧
        ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m)

/-- The normal Sylow two count leaves half the nonnormal odd Sylow budget
for groups with neither Sylow subgroup normal. -/
theorem smallPrimeOddPartBound_of_both_nonnormal_small_primes {T M C : ℕ}
    (hpower : PowerUpperBound M C) (hremaining : SmallPrimeBothNonnormalBound T) :
    SmallPrimeOddPartBound
      (max T (max 9 (max (M + 2) (max (Nat.log 2 (128 * C * C) + 2)
        (Nat.log 2 (128 * C ^ 3) + 2))))) := by
  let U := max T (max 9 (max (M + 2) (Nat.log 2 (128 * C ^ 3) + 2)))
  have hnon (m : ℕ) (hm : U ≤ m) :
      16 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ),
        gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)) n) ≤
          g (2 ^ m) := by
    simp only [U, max_le_iff] at hm
    have hbudget : 128 * C ^ 3 ≤ 2 ^ (m - 1) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (128 * C ^ 3)).le.trans
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hnormal := thirtyTwo_mul_sum_normal_two_small_prime_le hpower hm.2.1
      (show M ≤ m - 2 by omega) hbudget
    have hrem := hremaining m hm.1
    let P (n : ℕ) (G : FiniteGrp.{0}) := ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)
    have hterm (n : ℕ) : gWith (P n) n ≤ gWith HasNormalSylowTwo n +
        gWith (fun G => P n G ∧ ¬ HasNormalSylowTwo G) n := by
      have hcover : classesWith (P n) n ⊆ (classesWith HasNormalSylowTwo n ∪
          classesWith (fun G => P n G ∧ ¬ HasNormalSylowTwo G) n) := by
        rintro _ ⟨G, ⟨hG, hp⟩, rfl⟩
        by_cases hn : HasNormalSylowTwo G
        · exact Or.inl ⟨G, ⟨hG, hn⟩, rfl⟩
        · exact Or.inr ⟨G, ⟨hG, hp, hn⟩, rfl⟩
      exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
        (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)
    let s := (Ico 1 (2 ^ m)).filter fun n => oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ)
    have hsum : (∑ n ∈ s, gWith (P n) n) ≤ (∑ n ∈ s, gWith HasNormalSylowTwo n) +
        ∑ n ∈ s, gWith (fun G => P n G ∧ ¬ HasNormalSylowTwo G) n := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun n _ => hterm n
    change 32 * (∑ n ∈ s, gWith HasNormalSylowTwo n) ≤ g (2 ^ m) at hnormal
    change 32 * (∑ n ∈ s, gWith (fun G => P n G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) at hrem
    change 16 * (∑ n ∈ s, gWith (P n) n) ≤ g (2 ^ m)
    omega
  intro m hm
  exact smallPrimeOddPartBound_of_nonnormal_small_primes hpower hnon m (by
    simp only [U, max_le_iff] at hm ⊢
    omega)

end Erdos1160

/-- info: 'Erdos1160.smallPrimeOddPartBound_of_both_nonnormal_small_primes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.smallPrimeOddPartBound_of_both_nonnormal_small_primes
