module

public import Erdos1160.CumulativePredecessor
public import Erdos1160.DyadicThreeCarry

/-!
# Carrying the smaller dyadic order into the next interval

There is one order with odd part three in an upper half between successive
powers of two. Its classes with normal Sylow three account for the dyadic
order restored when the excluded largest dyadic order changes.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The upper half below `2^(m+1)` has only one order with odd part three. -/
theorem eq_three_mul_two_pow_of_oddPart_three_upper_half {m n : ℕ}
    (hlo : 2 ^ m < n) (hhi : n < 2 ^ (m + 1)) (hthree : oddPart n = 3) :
    n = 3 * 2 ^ (m - 1) := by
  let a := n.factorization 2
  have he : 2 ^ a * 3 = n := hthree ▸ two_pow_mul_oddPart n
  have hs : 2 ^ (a + 1) < 2 ^ (m + 1) := by
    calc
      2 ^ (a + 1) ≤ 2 ^ a * 3 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by decide)
      _ = n := he
      _ < _ := hhi
  have hb : 2 ^ m < 2 ^ (a + 2) := by
    calc
      2 ^ m < n := hlo
      _ = 2 ^ a * 3 := he.symm
      _ < _ := by
        rw [pow_add]
        exact Nat.mul_lt_mul_of_pos_left (by decide : 3 < 2 ^ 2) (Nat.two_pow_pos a)
  have hu := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hs
  have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hb
  rw [show m - 1 = a by omega, mul_comm, he]

private theorem upper_half_three_mem {m : ℕ} (hm : 0 < m) :
    3 * 2 ^ (m - 1) ∈ Ico (2 ^ m + 1) (2 ^ (m + 1)) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp only [Nat.succ_sub_one]
  refine mem_Ico.mpr ⟨Nat.succ_le_iff.mpr ?_, ?_⟩
  · rw [Nat.succ_eq_add_one, pow_succ, mul_comm (2 ^ a)]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 2 < 3) (Nat.two_pow_pos a)
  · rw [show a.succ + 1 = a + 2 by omega, pow_add, mul_comm (2 ^ a)]
    exact Nat.mul_lt_mul_of_pos_right (by decide : 3 < 2 ^ 2) (Nat.two_pow_pos a)

/-- When the immediately preceding dyadic order is omitted, the recursive
step pays for the restored dyadic order from the new normal Sylow three count. -/
theorem two_mul_cumulative_without_largest_succ_le {m : ℕ} (hm : 2 ≤ m) :
    2 * (∑ n ∈ (Ico 1 (2 ^ (m + 1))).erase (2 ^ m), g n) ≤
      2 * (∑ n ∈ (Ico 1 (2 ^ m)).erase (2 ^ (m - 1)), g n) +
      2 * g (3 * 2 ^ (m - 1)) + gWith (HasNormalPrime 3) (3 * 2 ^ (m - 1)) +
      2 * (∑ n ∈ Ico (2 ^ m + 1) (2 ^ (m + 1)) with oddPart n ≠ 3, g n) := by
  let B := Ico (2 ^ m + 1) (2 ^ (m + 1))
  let three := 3 * 2 ^ (m - 1)
  have hthree : three ∈ B := upper_half_three_mem (by omega)
  have hthreeOdd : oddPart three = 3 := by
    change oddPart (3 * 2 ^ (m - 1)) = 3
    rw [mul_comm, oddPart, Nat.ordCompl_pow_mul_of_not_dvd (m - 1) Nat.prime_two (by decide)]
  have hB : B.erase three = B.filter (fun n => oddPart n ≠ 3) := by
    ext n
    simp only [mem_erase, mem_filter]
    refine ⟨fun ⟨hne, hn⟩ => ⟨hn, fun hodd => hne ?_⟩,
      fun ⟨hn, hodd⟩ => ⟨fun h => hodd (h.symm ▸ hthreeOdd), hn⟩⟩
    exact eq_three_mul_two_pow_of_oddPart_three_upper_half (mem_Ico.mp hn).1
      (mem_Ico.mp hn).2 hodd
  have hrec : cumulativeWithoutPredecessor (m + 1) =
      cumulativeWithoutPredecessor m + g (2 ^ (m - 1)) + (∑ n ∈ B, g n) :=
    cumulativeWithoutPredecessor_succ (by omega)
  rw [← sum_erase_add B g hthree, hB] at hrec
  have hcarry : 2 * g (2 ^ (m - 1)) ≤ gWith (HasNormalPrime 3) three :=
    two_mul_g_two_pow_le_normal_three_classes (by omega)
  change 2 * cumulativeWithoutPredecessor (m + 1) ≤
    2 * cumulativeWithoutPredecessor m + 2 * g three +
      gWith (HasNormalPrime 3) three + 2 * (∑ n ∈ B.filter (fun n => oddPart n ≠ 3), g n)
  rw [hrec]
  omega

end Erdos1160

/-- info: 'Erdos1160.two_mul_cumulative_without_largest_succ_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.two_mul_cumulative_without_largest_succ_le
