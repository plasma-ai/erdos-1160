module

public import Erdos1160.JointFiniteSeedAfter3840And2304

import all Erdos1160.CumulativeElevenNormalPrimePower
import all Erdos1160.CumulativeElevenUpperHalfRegular
import all Erdos1160.CumulativeTwelveExpandedPrime
import all Erdos1160.CumulativeTwelveNonpowers
import all Erdos1160.JointFiniteSeedAfter3840
import all Erdos1160.JointFiniteSeedAfter3840And2304
import Erdos1160.FrattiniCoprimeSylow
import Erdos1160.NormalPrimePowerComplementCount
import Erdos1160.Order4056Count
import Erdos1160.OrderEightyOneCount
import Erdos1160.OrderFiftyFour
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.OrderOneTwentyFiveCount
import Erdos1160.OrderSevenHundredTwentyNine
import Erdos1160.OrderThirtySharp
import Erdos1160.OrderThirtyTwoRootMerge
import Erdos1160.OrderTwelve
import Erdos1160.OrderTwoHundredFortyThreeInversion
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PointwiseSeven
import Erdos1160.PrimePowerSylowSplitCount
import Erdos1160.PrimeTimesSmaller
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Normal prime-power Sylow counts in the exponent-twelve residual
-/

@[expose] public section

open Finset

namespace Erdos1160

private def smallComplementOrders : Finset ℕ :=
  {1, 6, 10, 12, 18, 20, 21, 28, 30, 52, 54, 98, 119}

private def smallComplementCap : ℕ → ℕ
  | 1 => 1
  | 6 => 2
  | 10 => 2
  | 12 => 7
  | 18 => 5
  | 20 => 8
  | 21 => 3
  | 28 => 8
  | 30 => 4
  | 52 => 8
  | 54 => 30
  | 98 => 163888
  | 119 => 7
  | _ => 0

private theorem g_le_smallComplementCap {m : ℕ} (hm : m ∈ smallComplementOrders) :
    g m ≤ smallComplementCap m := by
  simp only [smallComplementOrders, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g_one.le
  · exact g_six.le
  · simpa only [smallComplementCap, g_prime Nat.prime_two, mul_one] using
      g_prime_mul_le_of_lt Nat.prime_five (by decide : 0 < 2) (by decide)
  · exact g_twelve_le_seven
  · exact g_eighteen_le_five
  · simpa only [smallComplementCap, g_four] using
      g_prime_mul_le_of_lt Nat.prime_five (by decide : 0 < 4) (by decide)
  · simpa only [smallComplementCap, g_prime Nat.prime_three, mul_one] using
      g_prime_mul_le_of_lt Nat.prime_seven (by decide : 0 < 3) (by decide)
  · simpa only [smallComplementCap, g_four] using
      g_prime_mul_le_of_lt Nat.prime_seven (by decide : 0 < 4) (by decide)
  · exact g_thirty_le_four
  · simpa only [smallComplementCap, g_four] using
      g_prime_mul_le_of_lt (by decide : Nat.Prime 13) (by decide : 0 < 4) (by decide)
  · exact g_fifty_four_le_thirty
  · exact (pointwise_le_seven (m := 7) (by decide : 0 < 98) (by decide) (by decide)).trans
      g_one_hundred_twenty_eight_le
  · simpa only [smallComplementCap, g_prime Nat.prime_seven, mul_one] using
      g_prime_mul_le_of_lt (by decide : Nat.Prime 17) (by decide : 0 < 7) (by decide)

private def boundedPrimePowerCap (p a : ℕ) : ℕ :=
  if p ^ a = 32 then 51 else if p ^ a = 81 then 15 else if p ^ a = 125 then 5 else
  if p ^ a = 243 then 2310 else if p ^ a = 729 then 2951623314 else primePowerClassCap p a

private theorem g_le_boundedPrimePowerCap {p a : ℕ} (hp : p.Prime) :
    g (p ^ a) ≤ boundedPrimePowerCap p a := by
  unfold boundedPrimePowerCap
  split_ifs with h32 h81 h125 h243 h729
  · rw [h32]
    exact g_thirty_two_le_fifty_one
  · rw [h81]
    exact g_eighty_one_le_15
  · rw [h125]
    exact g_one_hundred_twenty_five_le_five
  · rw [h243]
    exact g_order243_le_2310
  · rw [h729]
    exact g_seven_hundred_twenty_nine_le_inner_actions
  · exact g_le_primePowerClassCap hp

private structure NormalPrimePowerRow where
  kernelPrime : ℕ
  kernelExponent : ℕ
  complementOrder : ℕ
  complementPrime : ℕ
  complementExponent : ℕ
  automorphismValuation : ℕ

private def normalPrimePowerRows : Array NormalPrimePowerRow :=
  #[
    ⟨7, 3, 6, 0, 0, 0⟩, ⟨23, 2, 4, 2, 2, 5⟩, ⟨19, 2, 6, 0, 0, 0⟩,
    ⟨11, 2, 18, 0, 0, 0⟩, ⟨13, 3, 1, 0, 0, 0⟩, ⟨47, 2, 1, 0, 0, 0⟩,
    ⟨17, 2, 8, 2, 3, 9⟩, ⟨7, 4, 1, 0, 0, 0⟩, ⟨11, 2, 20, 0, 0, 0⟩,
    ⟨5, 2, 98, 0, 0, 0⟩, ⟨5, 4, 4, 2, 2, 11⟩, ⟨29, 2, 3, 3, 1, 1⟩,
    ⟨7, 2, 52, 0, 0, 0⟩, ⟨17, 2, 9, 3, 2, 2⟩, ⟨7, 2, 54, 0, 0, 0⟩,
    ⟨11, 3, 2, 2, 1, 5⟩, ⟨3, 5, 11, 11, 1, 2⟩, ⟨13, 2, 16, 2, 4, 5⟩,
    ⟨37, 2, 2, 2, 1, 5⟩, ⟨53, 2, 1, 0, 0, 0⟩, ⟨31, 2, 3, 3, 1, 2⟩,
    ⟨19, 2, 8, 2, 3, 4⟩, ⟨5, 2, 119, 0, 0, 0⟩, ⟨11, 2, 25, 5, 2, 2⟩,
    ⟨13, 2, 18, 0, 0, 0⟩, ⟨7, 3, 9, 3, 2, 4⟩, ⟨5, 5, 1, 0, 0, 0⟩,
    ⟨23, 2, 6, 0, 0, 0⟩, ⟨19, 2, 9, 3, 2, 4⟩, ⟨11, 2, 27, 3, 3, 1⟩,
    ⟨41, 2, 2, 2, 1, 7⟩, ⟨29, 2, 4, 2, 2, 5⟩, ⟨5, 3, 27, 3, 3, 1⟩,
    ⟨13, 2, 20, 0, 0, 0⟩, ⟨11, 2, 28, 0, 0, 0⟩, ⟨7, 3, 10, 0, 0, 0⟩,
    ⟨17, 2, 12, 0, 0, 0⟩, ⟨59, 2, 1, 0, 0, 0⟩, ⟨13, 2, 21, 0, 0, 0⟩,
    ⟨19, 2, 10, 0, 0, 0⟩, ⟨11, 2, 30, 0, 0, 0⟩, ⟨3, 6, 5, 5, 1, 1⟩,
    ⟨43, 2, 2, 2, 1, 4⟩, ⟨61, 2, 1, 0, 0, 0⟩, ⟨31, 2, 4, 2, 2, 7⟩,
    ⟨11, 2, 32, 2, 5, 4⟩, ⟨7, 2, 81, 3, 4, 2⟩, ⟨11, 3, 3, 3, 1, 1⟩
  ]

private def normalPrimePowerOrder (i : Fin normalPrimePowerRows.size) : ℕ :=
  let r := normalPrimePowerRows[i]
  r.kernelPrime ^ r.kernelExponent * r.complementOrder

private def normalPrimePowerRowCap (i : Fin normalPrimePowerRows.size) : ℕ :=
  let r := normalPrimePowerRows[i]
  let p := r.kernelPrime
  let a := r.kernelExponent
  let m := r.complementOrder
  let q := r.complementPrime
  let b := r.complementExponent
  let B := q ^ r.automorphismValuation
  boundedPrimePowerCap p a *
    (if q = 0 then smallComplementCap m * (p ^ a) ^ (a * m.primeFactorsList.length)
     else boundedPrimePowerCap q b * B ^ b)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem normalPrimePowerRow_arithmetic :
    ∀ i : Fin normalPrimePowerRows.size,
      let r := normalPrimePowerRows[i]
      let p := r.kernelPrime
      let a := r.kernelExponent
      let m := r.complementOrder
      let q := r.complementPrime
      let b := r.complementExponent
      let B := q ^ r.automorphismValuation
      p.Prime ∧ 0 < m ∧ p.Coprime m ∧ sylowPrimeCountCheck p m = true ∧
        ((q = 0 ∧ m ∈ smallComplementOrders) ∨
          (q.Prime ∧ p ≠ q ∧ m = q ^ b ∧
            ∀ d : Fin (a + 1), q ^ (∏ j : Fin d.val, (p ^ d.val - p ^ j.val)).factorization q ≤ B)) := by
  decide +kernel

private theorem g_normalPrimePowerRow_le (i : Fin normalPrimePowerRows.size) :
    g (normalPrimePowerOrder i) ≤ normalPrimePowerRowCap i := by
  let r := normalPrimePowerRows[i]
  let p := r.kernelPrime
  let a := r.kernelExponent
  let m := r.complementOrder
  let q := r.complementPrime
  let b := r.complementExponent
  let B := q ^ r.automorphismValuation
  obtain ⟨hp, hm, hcop, hcheck, hbranch⟩ := normalPrimePowerRow_arithmetic i
  let : Fact p.Prime := ⟨hp⟩
  have huni (d : ℕ) (hd : d ∣ m) (he : d ≡ 1 [MOD p]) : d = 1 :=
    unique_sylow_count_of_check hp hm hcheck hd he
  change g (p ^ a * m) ≤ boundedPrimePowerCap p a *
    (if q = 0 then smallComplementCap m * (p ^ a) ^ (a * m.primeFactorsList.length)
     else boundedPrimePowerCap q b * B ^ b)
  rcases hbranch with ⟨hq, hsmall⟩ | ⟨hq, hpq, hpower, hgl⟩
  · rw [ite_eq_left hq]
    exact (g_prime_pow_mul_le_of_unique_sylow_count (a := a) hcop huni).trans
      (Nat.mul_le_mul (g_le_boundedPrimePowerCap hp)
        (Nat.mul_le_mul_right _ (g_le_smallComplementCap hsmall)))
  · let : Fact q.Prime := ⟨hq⟩
    change m = q ^ b at hpower
    rw [ite_eq_right hq.ne_zero, hpower]
    have hAut (K : FiniteGrp.{0}) (hK : Nat.card K = p ^ a) (S : Sylow q (MulAut K)) :
        Nat.card S ≤ B := by
      apply card_sylow_mulAut_le_of_prime_power hpq hK S
      intro d hd
      rw [Matrix.card_GL_field (𝔽 := ZMod p), ZMod.card]
      exact hgl ⟨d, Nat.lt_succ_of_le hd⟩
    have hbound := g_prime_pow_mul_prime_pow_le_of_sylow_aut
      (p := p) (a := a) (q := q) (b := b) (B := B) (hpower ▸ hcop)
      (Nat.pow_pos hq.pos) (hpower ▸ huni) hAut
    exact hbound.trans
      (Nat.mul_le_mul (g_le_boundedPrimePowerCap hp)
        (Nat.mul_le_mul_right _ (g_le_boundedPrimePowerCap hq)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem normalPrimePowerOrder_injective : Function.Injective normalPrimePowerOrder := by
  have h : ∀ i j : Fin normalPrimePowerRows.size,
      normalPrimePowerOrder i = normalPrimePowerOrder j → i = j := by
    decide +kernel
  exact h

private theorem mem_finiteSeedTwelveAfter3840And2304Orders_of_arithmetic {n : ℕ}
    (hlo : 2049 ≤ n) (hhi : n < 4096) (h3072 : n ≠ 3072) (h3840 : n ≠ 3840)
    (h2304 : n ≠ 2304) (hnone : (upperPrime n).isNone = true)
    (hprime : n ∉ finiteSeedTwelveExpandedPrimeOrders) :
    n ∈ finiteSeedTwelveAfter3840And2304Orders := by
  refine mem_erase.mpr ⟨h2304, mem_erase.mpr ⟨h3840, mem_sdiff.mpr ⟨?_, hprime⟩⟩⟩
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo, hhi⟩, ?_⟩, ?_⟩
  · intro h
    exact (by decide : (true : Bool) ≠ false) (hnone.symm.trans h)
  · exact fun h => h3072 (mem_singleton.mp h)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem normalPrimePowerRows_residual_arithmetic :
    ∀ i : Fin normalPrimePowerRows.size,
      let n := normalPrimePowerOrder i
      2049 ≤ n ∧ n < 4096 ∧ n ≠ 3072 ∧ n ≠ 3840 ∧ n ≠ 2304 ∧
        (upperPrime n).isNone = true ∧ n ∉ finiteSeedTwelveExpandedPrimeOrders := by
  decide +kernel

/-- The additional orders counted using forced normal prime-power Sylow subgroups. -/
noncomputable def finiteSeedTwelveNormalPrimePowerOrders : Finset ℕ :=
  {2058, 2116, 2166, 2178, 2197, 2209, 2312, 2401, 2420, 2450, 2500, 2523,
    2548, 2601, 2646, 2662, 2673, 2704, 2738, 2809, 2883, 2888, 2975, 3025,
    3042, 3087, 3125, 3174, 3249, 3267, 3362, 3364, 3375, 3380, 3388, 3430,
    3468, 3481, 3549, 3610, 3630, 3645, 3698, 3721, 3844, 3872, 3969, 3993,
    4056}

set_option maxRecDepth 10000 in
private theorem finiteSeedTwelveNormalPrimePowerOrders_eq :
    finiteSeedTwelveNormalPrimePowerOrders = insert 4056 (univ.image normalPrimePowerOrder) := by
  decide +kernel

private theorem finiteSeedTwelveNormalPrimePowerOrders_subset :
    finiteSeedTwelveNormalPrimePowerOrders ⊆ finiteSeedTwelveAfter3840And2304Orders := by
  intro n hn
  rw [finiteSeedTwelveNormalPrimePowerOrders_eq] at hn
  rcases mem_insert.mp hn with rfl | hn
  · exact mem_finiteSeedTwelveAfter3840And2304Orders_of_arithmetic
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    obtain ⟨hlo, hhi, h3072, h3840, h2304, hnone, hprime⟩ := normalPrimePowerRows_residual_arithmetic i
    exact mem_finiteSeedTwelveAfter3840And2304Orders_of_arithmetic hlo hhi h3072 h3840 h2304 hnone hprime

/-- The 49 orders with forced normal prime-power Sylow subgroups have
a group-count subtotal at most 2,290,950,429,644,638,307. -/
theorem sum_g_finiteSeedTwelveNormalPrimePowerOrders_le :
    ∑ n ∈ finiteSeedTwelveNormalPrimePowerOrders, g n ≤ 2290950429644638307 := by
  rw [finiteSeedTwelveNormalPrimePowerOrders_eq, sum_insert (by decide +kernel),
    sum_image normalPrimePowerOrder_injective.injOn]
  have hrows : (∑ i : Fin normalPrimePowerRows.size, normalPrimePowerRowCap i) ≤ 2290950398728423523 := by
    decide +kernel
  exact Nat.add_le_add g_order4056_le ((sum_le_sum fun i _ => g_normalPrimePowerRow_le i).trans hrows)

/-- The exponent-twelve orders remaining after the normal prime-power count. -/
noncomputable def finiteSeedTwelveAfterNormalPrimePowerOrders : Finset ℕ :=
  finiteSeedTwelveAfter3840And2304Orders \ finiteSeedTwelveNormalPrimePowerOrders

/-- Add the counted normal prime-power classes to the remaining subtotal. -/
theorem finiteSeedTwelve_sum_le_add_normal_prime_powers {B : ℕ}
    (h : ∑ n ∈ finiteSeedTwelveAfterNormalPrimePowerOrders, g n ≤ B) :
    ∑ n ∈ finiteSeedTwelveAfter3840And2304Orders, g n ≤ B + 2290950429644638307 := by
  rw [← sum_sdiff finiteSeedTwelveNormalPrimePowerOrders_subset, ← finiteSeedTwelveAfterNormalPrimePowerOrders]
  exact Nat.add_le_add h sum_g_finiteSeedTwelveNormalPrimePowerOrders_le

/-- The finite seed after counting the additional normal prime-power Sylow families. -/
theorem finiteCumulative_thirteen_of_two_higman_ranks_and_normal_prime_powers
    (h12 : ∑ n ∈ finiteSeedTwelveAfterNormalPrimePowerOrders, g n ≤ 386315752552607649162)
    (h1024 : gWith Order1024RankFourFiveMixedThirtyTwoResidual 1024 ≤ 18510852733720502) :
    FiniteCumulative 13 :=
  finiteCumulative_thirteen_of_two_higman_ranks_and_orders3840_and_2304
    ((finiteSeedTwelve_sum_le_add_normal_prime_powers h12).trans_eq (by decide +kernel)) h1024

end Erdos1160

/--
info: 'Erdos1160.sum_g_finiteSeedTwelveNormalPrimePowerOrders_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_g_finiteSeedTwelveNormalPrimePowerOrders_le

/--
info: 'Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_normal_prime_powers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_thirteen_of_two_higman_ranks_and_normal_prime_powers
