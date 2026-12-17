module

public import Erdos1160.NineFifteen
public import Erdos1160.PrimeBinaryRanks
public import Erdos1160.PrimeSquareBinaryCore

import Erdos1160.Order1024ClassBound
import Erdos1160.Order256RankBudget
import all Erdos1160.Order3584Count
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Erdos1160.OrderThirtyTwoRootMerge
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import all Erdos1160.PrimeBinaryCover
import all Erdos1160.PrimeBinaryRanks
import Erdos1160.SmallOddPartPointwiseJoin

/-!
# Prime-square odd parts through exponent eighteen

For primes above five, the linear action bound uses only the rank and
the prime-square part is at most the whole order. At five the period of
two modulo five gives the smaller Sylow subgroup bound needed for the
extra binary factor. The comparison at nine is independent.
-/

@[expose] public section

namespace Erdos1160.SquareKernel

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def kernels (r : ℕ) : ℕ :=
  match r with
  | 6 => 267
  | 7 => 73365
  | 8 => 1966301197
  | 9 => 2 ^ 48
  | 10 => 2 ^ 60
  | 11 => 2 ^ 91
  | 12 => 2 ^ 120
  | 13 => 2 ^ 153
  | _ => 51

private theorem kernels_le (r : ℕ) (h : r ≤ 13) : g (2 ^ r) ≤ kernels r := by
  by_cases hr : r ≤ 5
  · have he : kernels r = 51 := by interval_cases r <;> rfl
    rw [he]
    exact (g_pow_mono hr).trans g_thirty_two_le_fifty_one
  interval_cases r
  · exact g_sixty_four_le_267
  · exact g_one_hundred_twenty_eight_le_73365
  · exact order256_count_le_1966301197
  · exact order512_le_two_pow48
  · exact order1024_classes_le_two_pow60
  · exact PrimeBinary.binary_eleven
  · exact PrimeBinary.binary_twelve
  · exact PrimeBinary.binary_thirteen

private theorem five {a : ℕ} (ha : a ≤ 13) :
    g (2 ^ a * 5 ^ 2) ≤ estimate a 250000 kernels (fun r => 5 ^ (r / 4)) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine count_le (by decide) (by decide) _ _ (fun r hr => kernels_le r (hr.trans ha)) ?_
  exact fun r hr => five_sylow (hr.trans ha)

private theorem large {p a : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (hs : p ^ 2 ≤ 2 ^ 18)
    (ha : a ≤ 12) : g (2 ^ a * p ^ 2) ≤ estimate a (2 ^ 58) kernels (fun r => 2 ^ r) := by
  have hM : 2 * (2 * p ^ 2) ^ 3 ≤ 2 ^ 58 :=
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hs) 3)).trans (by decide)
  refine count_le (by omega) hM _ _ (fun r hr => kernels_le r (by omega)) ?_
  intro r hr N _ _ hN R
  have h := rank_le_of_card_two_pow N hN
  exact (PrimeBinary.sylow_le_of_rank_lt (by omega : 5 ≤ p)
    (IsPGroup.of_card hN) (by omega) R).trans (Nat.pow_le_pow_right Nat.two_pos h)

theorem interval {p a m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 16 ≤ m) (hm' : m ≤ 18)
    (h : 2 ^ a * p ^ 2 ≤ 2 ^ m) : g (2 ^ a * p ^ 2) < g (2 ^ m) := by
  have hp := (Fact.out : p.Prime)
  have hgap (b : ℕ) (hb : 2 ^ b < p ^ 2) : a + b < m := by
    apply (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    rw [pow_add]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos a)) h
  by_cases he : p = 3
  · subst p
    have := hgap 3 (by decide)
    exact NineFifteen.strict (Or.inl rfl) (by omega) h
  apply lt_of_lt_of_le _ (Higman.higmanLowerBoundEval_le m)
  by_cases he' : p = 5
  · subst p
    have := hgap 4 (by decide)
    refine lt_of_le_of_lt ((g_two_pow_mul_mono_left _ (show a ≤ m - 5 by omega)).trans
      (five (by omega))) ?_
    interval_cases m <;> decide +kernel
  have hp7 : 7 ≤ p := by
    by_contra! hlt
    interval_cases p <;> contradiction
  have hs := (Nat.le_mul_of_pos_left (p ^ 2) (Nat.two_pow_pos a)).trans
    (h.trans (Nat.pow_le_pow_right Nat.two_pos hm'))
  have := hgap 5 (lt_of_lt_of_le (by decide : 2 ^ 5 < 7 ^ 2) (Nat.pow_le_pow_left hp7 2))
  refine lt_of_le_of_lt ((g_two_pow_mul_mono_left _ (show a ≤ m - 6 by omega)).trans
    (large hp7 hs (by omega))) ?_
  interval_cases m <;> decide +kernel

end Erdos1160.SquareKernel

/-- info: 'Erdos1160.SquareKernel.interval' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SquareKernel.interval
