module

public import Erdos1160.OddTwentyOneSolvableTowerCount

import Mathlib.Tactic.Ring

/-!
# The effective solvable count at odd part twenty-one
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Each of the three possible tower lengths contributes at most one
per-order allowance. -/
theorem mul_odd_twenty_one_solvable_order_le {M C a m L : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : L * C ≤ 2 ^ m) (hn : 2 ^ a * 21 < 2 ^ m) :
    L * 2 ^ m * gWith (fun E => Group.IsSolvable E) (2 ^ a * 21) ≤ 3 * g (2 ^ m) := by
  let n := 2 ^ a * 21
  let T (u : ℕ) (E : FiniteGrp.{0}) := u ≤ a ∧ OddTwentyOneSolvableCoreTower (a - u) u E
  have hcover : classesWith (fun E => Group.IsSolvable E) n ⊆
      classesWith (T 0) n ∪ (classesWith (T 1) n ∪ classesWith (T 2) n) := by
    rintro _ ⟨E, ⟨hE, hsolv⟩, rfl⟩
    rcases oddTwentyOneSolvableCoreTower_cases hE hsolv with h | h | h
    · exact Or.inl ⟨E, ⟨hE, Nat.zero_le a, by simpa only [Nat.sub_zero] using h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨E, ⟨hE, h⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨E, ⟨hE, h⟩, rfl⟩)
  have hcount : gWith (fun E => Group.IsSolvable E) n ≤
      gWith (T 0) n + (gWith (T 1) n + gWith (T 2) n) :=
    (Set.ncard_le_ncard hcover ((classesWith_finite _ n).union
      ((classesWith_finite _ n).union (classesWith_finite _ n)))).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _))
  have hone (u : ℕ) (hu : u ≤ 2) : L * 2 ^ m * gWith (T u) n ≤ g (2 ^ m) := by
    by_cases hua : u ≤ a
    · have hlt : 2 ^ (a - u) * (2 ^ u * 21) < 2 ^ m := by
        rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hua]
      have hsub : gWith (T u) n ≤
          gWith (OddTwentyOneSolvableCoreTower (a - u) u) n := by
        apply Set.ncard_le_ncard _ (classesWith_finite _ _)
        apply Set.image_mono
        exact fun E h => ⟨h.1, h.2.2⟩
      have htower := gWith_solvable_odd_twenty_one_tower_le (a - u) u hu
      rw [Nat.sub_add_cancel hua] at htower
      exact mul_odd_twenty_one_solvable_tower_count_le hpower hm hM hbudget hu hlt
        (hsub.trans htower)
    · have hz : classesWith (T u) n = ∅ := by
        ext x
        constructor
        · rintro ⟨E, ⟨_, hE⟩, _⟩
          exact (hua hE.1).elim
        · simp
      have hcountZero : gWith (T u) n = 0 := by
        change (classesWith (T u) n).ncard = 0
        rw [hz, Set.ncard_empty]
      simp [hcountZero]
  apply (Nat.mul_le_mul_left _ hcount).trans
  rw [Nat.mul_add, Nat.mul_add]
  have hzero := hone 0 (by decide)
  have hfirst := hone 1 (by decide)
  have hsecond := hone 2 (by decide)
  omega

/-- All solvable classes of odd part twenty-one occupy at most one quarter
of the original factor-sixty-four allowance. -/
theorem mul_sum_odd_twenty_one_solvable_le {M C m : ℕ}
    (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 10 * M ≤ 7 * m)
    (hbudget : 64 * C ≤ 2 ^ m) :
    256 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 21,
      gWith (fun E => Group.IsSolvable E) n) ≤ g (2 ^ m) := by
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
  have hroom : 12 * m ≤ 2 ^ m := calc
    _ ≤ 16 * (m - 4 + 1) := by omega
    _ ≤ 16 * 2 ^ (m - 4) := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = _ := by
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, mul_comm, ← pow_add,
        Nat.sub_add_cancel (by omega : 4 ≤ m)]
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = 4 * (∑ n ∈ O, 64 * 2 ^ m * gWith (fun E => Group.IsSolvable E) n) := by
      rw [← mul_sum]
      ring
    _ ≤ 4 * (∑ _n ∈ O, 3 * g (2 ^ m)) := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro n hn
      have heq := hord hn
      have hlt : 2 ^ n.factorization 2 * 21 < 2 ^ m := heq.symm ▸ (mem_Ico.mp (mem_filter.mp hn).1).2
      exact heq ▸ mul_odd_twenty_one_solvable_order_le hpower hm hM hbudget hlt
    _ = (12 * O.card) * g (2 ^ m) := by
      rw [sum_const, nsmul_eq_mul]
      change 4 * (O.card * (3 * g (2 ^ m))) = (12 * O.card) * g (2 ^ m)
      rw [← mul_assoc O.card 3, mul_comm O.card 3, ← mul_assoc 4, ← mul_assoc 4 3]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ hcard).trans hroom)

end Erdos1160

/-- info: 'Erdos1160.mul_odd_twenty_one_solvable_order_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_odd_twenty_one_solvable_order_le

/-- info: 'Erdos1160.mul_sum_odd_twenty_one_solvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_odd_twenty_one_solvable_le
