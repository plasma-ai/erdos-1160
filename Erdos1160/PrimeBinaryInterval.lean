module

public import Erdos1160.PrimeBinaryRanks
public import Erdos1160.OddThreeRankCount

import all Erdos1160.BinaryRankStep
import all Erdos1160.PrimeBinaryRanks
import all Erdos1160.PrimeBinaryCover
import all Erdos1160.Order24576RankReduction
import Erdos1160.Order24576Count
import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.DihedralBinaryKernelCount

/-! # Prime odd parts through binary exponent fifteen -/

@[expose] public section

namespace Erdos1160.PrimeBinary

open BinaryParents

set_option exponentiation.threshold 512
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem binary_fifteen_rank : g (2 ^ 15) ≤ 2 ^ 274 :=
  (binary_by_rank (r := 14) ranks_fourteen).trans (by decide +kernel)

variable {p : ℕ} [Fact p.Prime]

private theorem sylow_fifteen {N : Type} [Group N] [Finite N] (hp2 : p ≠ 2)
    (hN : Nat.card N = 2 ^ 15) (S : Sylow p (MulAut N)) : Nat.card S ≤ 2 ^ 16 := by
  have hd := rank_le_of_card_two_pow N hN
  have ht : IsPGroup 2 N := IsPGroup.of_card hN
  by_cases hs : Group.rank N ≤ 14
  · exact (sylow_rank_bound hp2 ht hs S).trans (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have he : Group.rank N = 15 := by omega
  by_cases hp : 5 < p
  · exact (sylow_le_of_rank_lt hp.le ht (by omega) S).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hprime := (Fact.out : p.Prime)
  have h := Nat.le_of_dvd (pow_pos hprime.pos _) (card_sylow_mulAut_dvd_gl_prime_part hp2 ht S)
  rw [he] at h
  apply h.trans
  have := hprime.two_le
  interval_cases p <;> first | decide +kernel | contradiction

theorem fifteen_le (hp2 : p ≠ 2) : g (2 ^ 15 * p) ≤ 16 * 2 ^ 290 := by
  refine count_le_of_branches (a := 15) (B := 2 ^ 290) hp2 ?_ ?_ ?_
  · apply (normal_le hp2 (fun _ hN S => sylow_fifteen hp2 hN S)).trans
    exact (Nat.mul_le_mul_left _ binary_fifteen_rank).trans (by decide)
  · intro _
    exact (dihedral_by_rank hp2 (r := 14) (by decide) ranks_fourteen).trans (by decide +kernel)
  · intro b hb hba h4
    have hp : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    by_cases h : b = 2
    · subst b
      exact (affine_by_rank (b := 2) hp (r := 13) (by decide)
        (rank_classes_le _ order8192_exceptional_le)).trans (by decide +kernel)
    exact (large_image hp (k := 12) (by decide) hba (by omega)).trans
      ((Nat.mul_le_mul_right _ binary_twelve).trans (by decide))

theorem fifteen (hp2 : p ≠ 2) : g (2 ^ 15 * p) < g (2 ^ 18) :=
  lt_of_le_of_lt (fifteen_le hp2)
    (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 18))

/-- For a prime odd part, a single cutoff on the binary exponent works
throughout the remaining dyadic intervals. -/
theorem interval {m a : ℕ} (hp : p ≠ 2) (hm : 16 ≤ m) (ha₁ : a ≤ 15)
    (h : 2 ^ a * p ≤ 2 ^ m) :
    g (2 ^ a * p) < g (2 ^ m) := by
  have hprime := (Fact.out : p.Prime)
  have hp3 : 3 ≤ p := by have := hprime.two_le; omega
  have ha : a + 2 ≤ m := by
    by_contra! he
    have hle := Nat.pow_le_pow_right Nat.two_pos (show m ≤ a + 1 by omega)
    rw [pow_succ] at hle
    exact (Nat.mul_lt_mul_of_pos_left (by omega : 2 < p) (Nat.two_pow_pos a)).not_ge
      (h.trans hle)
  have htop (ht : a + 2 = m) : p = 3 := by
    rw [← ht, pow_add] at h
    have hle : p ≤ 4 := Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos a)
    have hne : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hprime)
    omega
  by_cases h16 : m = 16
  · subst m
    by_cases h14 : a = 14
    · subst a
      have hp' := htop rfl
      subst p
      exact strict49152
    exact pointwise hp hm (Or.inl (by omega))
  by_cases ht : a + 2 = m
  · have hp' := htop ht
    subst p
    rw [show a = 15 by omega, show m = 17 by omega]
    exact strict98304
  by_cases h15 : a = 15
  · subst a
    exact lt_of_lt_of_le (fifteen hp) (g_pow_mono (by omega))
  exact pointwise hp hm (by omega)

end Erdos1160.PrimeBinary

/-- info: 'Erdos1160.PrimeBinary.fifteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimeBinary.fifteen

/-- info: 'Erdos1160.PrimeBinary.interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimeBinary.interval
