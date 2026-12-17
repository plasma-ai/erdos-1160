module

public import Erdos1160.OddTwentyOneCoreQuotientSum
public import Erdos1160.OddTwentyOneHighRankCoreBudget
public import Erdos1160.OddTwentyOneHighRankCoreExtension
public import Erdos1160.OddTwentyOneLowRankCoreBudget
public import Erdos1160.OddParts

import all Erdos1160.RestrictedQuotientExtensionCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The eventual comparison for all orders of odd part twenty-one
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance oddTwentyOneEventualTailPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The higher-rank classes from all bounded binary core quotients. -/
abbrev OddTwentyOneHighRankCoreFamily :=
  OddTwentyOneCoreQuotientFamily (fun r Q E => OddTwentyOneHighRankCoreExtension r Q E)

private theorem odd_twenty_one_quotient_card_le {u : ℕ} (hu : u ≤ 18) (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 2 ^ u * 21) : Nat.card Q ≤ 2 ^ 23 := by
  rw [hQ]
  exact (Nat.mul_le_mul_right 21 (Nat.pow_le_pow_right (by decide : 0 < 2) hu)).trans (by decide)

/-- Summing higher-rank extensions over all possible bounded quotients
adds only the uniform quotient-catalogue factor. -/
theorem gWith_odd_twenty_one_high_rank_core_family_le (a : ℕ) :
    (gWith (OddTwentyOneHighRankCoreFamily a) (2 ^ a * 21) : ℝ) ≤
      (2 : ℝ) ^ oddTwentyOneHighRankCoreWeight a := by
  let w : ℝ := 5 / 72 * (a : ℝ) ^ 3 + 2 ^ 23 * (a : ℝ) ^ 2 + (2 ^ 46 + 3) * a
  have hfixed (u : ℕ) (hu : u ≤ 18) (hua : u ≤ a) (Q : FiniteGrp.{0})
      (hQ : Nat.card Q = 2 ^ u * 21) :
      (gWith (OddTwentyOneHighRankCoreExtension (a - u) Q) (2 ^ a * 21) : ℝ) ≤
        (2 : ℝ) ^ w := by
    have heq : 2 ^ (a - u) * Nat.card Q = 2 ^ a * 21 := by
      rw [hQ, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hua]
    rw [← heq]
    apply (gWith_odd_twenty_one_high_rank_core_extension_le (a - u) Q).trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hr : ((a - u : ℕ) : ℝ) ≤ a := by exact_mod_cast Nat.sub_le a u
    have hq : (Nat.card Q : ℝ) ≤ (2 : ℝ) ^ 23 := by
      exact_mod_cast odd_twenty_one_quotient_card_le hu Q hQ
    have hq2 : (Nat.card Q : ℝ) ^ 2 ≤ (2 : ℝ) ^ 46 := by
      have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ Nat.card Q by positivity) hq 2
      rwa [← pow_mul] at h
    have he : w = 5 / 72 * (a : ℝ) ^ 3 + 3 * a +
        2 ^ 23 * (a : ℝ) ^ 2 + (2 : ℝ) ^ 46 * a := by unfold w; ring
    rw [he]
    gcongr
  have hbound :=
    gWith_odd_twenty_one_core_quotient_family_real_le
      (fun r Q E => OddTwentyOneHighRankCoreExtension r Q E) a ((2 : ℝ) ^ w) (by positivity)
      (by
        rintro r Q Q' E e ⟨N, hN, hNr, ⟨S⟩⟩
        exact ⟨N, hN, hNr, ⟨changeQuotient e.symm S⟩⟩)
      (fun u hu hua Q hQ _ => hfixed u hu hua Q hQ)
  calc
    _ ≤ (2 : ℝ) ^ 1325 * (2 : ℝ) ^ w := hbound
    _ = _ := by
      rw [← Real.rpow_natCast (2 : ℝ) 1325, ← Real.rpow_add two_pos]
      congr 1
      unfold oddTwentyOneHighRankCoreWeight w
      push_cast
      ring

/-- The low and high rank families cover all groups of a fixed order
whose odd part is twenty-one. -/
theorem g_odd_twenty_one_le_rank_core_counts (a : ℕ) :
    g (2 ^ a * 21) ≤
      gWith (OddTwentyOneLowRankCoreFamily a) (2 ^ a * 21) +
      gWith (OddTwentyOneHighRankCoreFamily a) (2 ^ a * 21) := by
  let n := 2 ^ a * 21
  have hsub : (cls '' {E : FiniteGrp.{0} | Nat.card E = n}) ⊆
      classesWith (OddTwentyOneLowRankCoreFamily a) n ∪
        classesWith (OddTwentyOneHighRankCoreFamily a) n := by
    rintro _ ⟨E, hE, rfl⟩
    let P : Sylow 2 E := Classical.choice inferInstance
    obtain ⟨r, u, hsum, hu, hker, hQ, hcore⟩ := exists_odd_twenty_one_binary_core_quotient P hE
    let K := P.normalCore
    let Q := E ⧸ K
    have hua : u ≤ a := by omega
    have hK : Nat.card K = 2 ^ (a - u) := by rwa [show a - u = r by omega]
    let S : GroupExtension K E Q := extensionOfQuotient K (MulEquiv.refl Q)
    by_cases hl : 6 * Group.rank K ≤ 5 * (a - u)
    · exact Or.inl ⟨E, ⟨hE, u, hu, hua, FiniteGrp.of Q, hQ, hcore,
        FiniteGrp.of K, hK, hl, ⟨S⟩⟩, rfl⟩
    · have hhigh : 5 * (a - u) ≤ 6 * Group.rank K := by omega
      exact Or.inr ⟨E, ⟨hE, u, hu, hua, FiniteGrp.of Q, hQ, hcore,
        FiniteGrp.of K, hK, hhigh, ⟨S⟩⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub ((classesWith_finite _ n).union
    (classesWith_finite _ n))).trans (Set.ncard_union_le _ _)

/-- Both ranks fit the same per-order allowance after the eventual
higher-rank threshold. -/
theorem mul_odd_twenty_one_eventual_order_le {M C m a L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 2 ^ 31 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 2 * L * C ≤ 2 ^ m) (hL : 2 * L ≤ 2 ^ m) (hn : 2 ^ a * 21 < 2 ^ m) :
    L * 2 ^ m * g (2 ^ a * 21) ≤ g (2 ^ m) := by
  have ha : a ≤ m := by
    have hp := (Nat.le_mul_of_pos_right (2 ^ a) (by decide : 0 < 21)).trans_lt hn
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hp).le
  have hm' : 12000 ≤ m := (by decide : 12000 ≤ 2 ^ 31).trans hm
  have hlo := mul_odd_twenty_one_low_rank_core_count_le (L := 2 * L)
    hpower hm' hM hbudget hn (gWith_odd_twenty_one_low_rank_core_family_le a)
  have hhi := mul_odd_twenty_one_high_rank_core_count_le (L := 2 * L)
    hm ha hL (gWith_odd_twenty_one_high_rank_core_family_le a)
  have hmul (x : ℕ) : 2 * L * 2 ^ m * x = 2 * (L * 2 ^ m * x) := by ring
  rw [hmul] at hlo hhi
  apply (Nat.mul_le_mul_left (L * 2 ^ m) (g_odd_twenty_one_le_rank_core_counts a)).trans
  rw [Nat.mul_add]
  omega

/-- The original factor-64 allowance eventually covers every order
whose odd part is twenty-one. -/
theorem mul_sum_odd_twenty_one_eventual_le {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm : 2 ^ 31 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 21, g n) ≤ g (2 ^ m) := by
  let O := (Ico 1 (2 ^ m)).filter fun n => oddPart n = 21
  have hord {n : ℕ} (hn : n ∈ O) : 2 ^ n.factorization 2 * 21 = n :=
    (mem_filter.mp hn).2 ▸ two_pow_mul_oddPart n
  have hcard : O.card ≤ m := calc
    _ ≤ (range m).card := by
      apply card_le_card_of_injOn (fun n => n.factorization 2)
      · intro n hn
        have hlt : n < 2 ^ m := (mem_Ico.mp (mem_filter.mp hn).1).2
        have hle : 2 ^ n.factorization 2 ≤ n := calc
          _ ≤ 2 ^ n.factorization 2 * 21 := Nat.le_mul_of_pos_right _ (by decide)
          _ = _ := hord hn
        exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hle.trans_lt hlt))
      · intro n hn k hk h
        exact (hord hn).symm.trans ((congrArg (fun u : ℕ => 2 ^ u * 21) h).trans (hord hk))
    _ = _ := card_range _
  have hm' : 6 ≤ m := (by decide : 6 ≤ 2 ^ 31).trans hm
  have hroom : 2 * m ≤ 2 ^ m := calc
    _ ≤ 2 * (m - 1 + 1) := by omega
    _ ≤ 2 * 2 ^ (m - 1) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = _ := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have h32 : 2 * 32 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide : 0 < 2) hm'
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = 2 * (∑ n ∈ O, 32 * 2 ^ m * g n) := by rw [← mul_sum]; ring
    _ ≤ 2 * (∑ _n ∈ O, g (2 ^ m)) := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro n hn
      have hlt : n < 2 ^ m := (mem_Ico.mp (mem_filter.mp hn).1).2
      have heq := hord hn
      exact heq ▸ mul_odd_twenty_one_eventual_order_le
        (L := 32) hpower hm hM hbudget h32 (heq.symm ▸ hlt)
    _ = (2 * O.card) * g (2 ^ m) := by simp [mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hcard).trans hroom)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_odd_twenty_one_eventual_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_odd_twenty_one_eventual_le
