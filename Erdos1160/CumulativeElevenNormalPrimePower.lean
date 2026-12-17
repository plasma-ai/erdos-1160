module

public import Erdos1160.OrderThousandFourHundredFiftyEight
import Erdos1160.FrattiniCoprimeSylow
import Erdos1160.OrderEight
import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.OrderTwentySeven
import Erdos1160.PrimeCubeCount
import Erdos1160.PrimeGroupCode
import Erdos1160.PrimePowerSylowSplitCount
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Normal odd prime-power kernels in the exponent eleven sum

The rows list an odd prime-power kernel, a prime-power complement and
a bound for the complement-prime part of the kernel's automorphism group.
The bound at order 1458 counts involutions to keep the subtotal small.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Erdos1160

private def primePowerClassCap (p a : ℕ) : ℕ :=
  match a with
  | 0 | 1 => 1
  | 2 => 2
  | 3 => if p = 2 ∨ p = 3 then 5 else p + p ^ 3
  | 4 => if p = 2 then 14 else p ^ 10
  | 5 => if p = 3 then 16095 else p ^ 20
  | a => p ^ (a + 1).choose 3

private theorem g_le_primePowerClassCap {p a : ℕ} (hp : p.Prime) :
    g (p ^ a) ≤ primePowerClassCap p a := by
  let : Fact p.Prime := ⟨hp⟩
  match a with
  | 0 => simpa only [pow_zero, primePowerClassCap] using g_one.le
  | 1 => simpa only [pow_one, primePowerClassCap] using (g_prime hp).le
  | 2 => exact (g_prime_sq hp).le
  | 3 =>
    rcases eq_or_ne p 2 with rfl | h2
    · simpa [primePowerClassCap] using g_eight_le_five
    rcases eq_or_ne p 3 with rfl | h3
    · simpa [primePowerClassCap] using g_twenty_seven_le_five
    simpa [primePowerClassCap, h2, h3] using g_prime_cube_le hp
  | 4 =>
    rcases eq_or_ne p 2 with rfl | h2
    · simpa [primePowerClassCap] using g_sixteen_le_fourteen
    have hc : (5 : ℕ).choose 3 = 10 := by decide
    simpa [primePowerClassCap, h2, hc] using (PrimePresentation.g_prime_pow_le (p := p) (n := 4))
  | 5 =>
    rcases eq_or_ne p 3 with rfl | h3
    · simpa [primePowerClassCap] using g_order243_le
    have hc : (6 : ℕ).choose 3 = 20 := by decide
    simpa [primePowerClassCap, h3, hc] using (PrimePresentation.g_prime_pow_le (p := p) (n := 5))
  | a + 6 => exact PrimePresentation.g_prime_pow_le

private structure SplitRow where
  kernelPrime : ℕ
  kernelExponent : ℕ
  complementPrime : ℕ
  complementExponent : ℕ
  sylowAutomorphismCap : ℕ

private def splitRows : Array SplitRow :=
  #[⟨7, 3, 3, 1, 81⟩, ⟨23, 2, 2, 1, 32⟩, ⟨19, 2, 3, 1, 81⟩,
    ⟨11, 2, 3, 2, 3⟩, ⟨5, 3, 3, 2, 3⟩, ⟨17, 2, 2, 2, 512⟩,
    ⟨13, 2, 7, 1, 7⟩, ⟨3, 5, 5, 1, 5⟩, ⟨7, 2, 5, 2, 1⟩,
    ⟨5, 4, 2, 1, 2048⟩, ⟨7, 2, 3, 3, 9⟩, ⟨11, 3, 2, 0, 32⟩,
    ⟨13, 2, 2, 3, 32⟩, ⟨37, 2, 2, 0, 32⟩, ⟨7, 3, 2, 2, 64⟩,
    ⟨19, 2, 2, 2, 16⟩, ⟨13, 2, 3, 2, 9⟩, ⟨23, 2, 3, 1, 3⟩,
    ⟨41, 2, 2, 0, 128⟩, ⟨29, 2, 2, 1, 32⟩, ⟨19, 2, 5, 1, 5⟩,
    ⟨43, 2, 2, 0, 16⟩, ⟨5, 4, 3, 1, 9⟩, ⟨31, 2, 2, 1, 128⟩,
    ⟨11, 2, 2, 4, 16⟩]

private def splitRowOrder (r : SplitRow) : ℕ :=
  r.kernelPrime ^ r.kernelExponent * r.complementPrime ^ r.complementExponent

private def splitRowBound (r : SplitRow) : ℕ :=
  primePowerClassCap r.kernelPrime r.kernelExponent *
    (primePowerClassCap r.complementPrime r.complementExponent *
      r.sylowAutomorphismCap ^ r.complementExponent)

private theorem splitRow_arithmetic :
    ∀ i : Fin splitRows.size,
      let r := splitRows[i]
      let p := r.kernelPrime
      let a := r.kernelExponent
      let q := r.complementPrime
      let b := r.complementExponent
      let B := r.sylowAutomorphismCap
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ p.Coprime (q ^ b) ∧ 0 < B ∧
        (∀ d : Fin (q ^ b + 1), d.val ∣ q ^ b → d.val ≡ 1 [MOD p] → d.val = 1) ∧
        (∀ d : Fin (a + 1),
          q ^ (∏ j : Fin d.val, (p ^ d.val - p ^ j.val)).factorization q ≤ B) := by
  decide +kernel

private theorem g_splitRow_le (i : Fin splitRows.size) :
    g (splitRowOrder splitRows[i]) ≤ splitRowBound splitRows[i] := by
  let r := splitRows[i]
  let p := r.kernelPrime
  let a := r.kernelExponent
  let q := r.complementPrime
  let b := r.complementExponent
  let B := r.sylowAutomorphismCap
  obtain ⟨hp, hq, hpq, hcop, hB, hcount, hgl⟩ := splitRow_arithmetic i
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hcount' (d : ℕ) (hd : d ∣ q ^ b) (hm : d ≡ 1 [MOD p]) : d = 1 :=
    hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pow_pos hq.pos) hd)⟩ hd hm
  have hAut (K : FiniteGrp.{0}) (hK : Nat.card K = p ^ a) (S : Sylow q (MulAut K)) :
      Nat.card S ≤ B := by
    apply card_sylow_mulAut_le_of_prime_power hpq hK S
    intro d hd
    rw [Matrix.card_GL_field (𝔽 := ZMod p), ZMod.card]
    exact hgl ⟨d, Nat.lt_succ_of_le hd⟩
  exact (g_prime_pow_mul_prime_pow_le_of_sylow_aut hcop hB hcount' hAut).trans
    (Nat.mul_le_mul (g_le_primePowerClassCap hp) (Nat.mul_le_mul_right _ (g_le_primePowerClassCap hq)))

private def splitPrimePowerOrder : Fin splitRows.size → ℕ :=
  fun i => splitRowOrder splitRows[i]

private theorem splitPrimePowerOrder_injective : Function.Injective splitPrimePowerOrder := by
  have h : ∀ i j : Fin splitRows.size, splitPrimePowerOrder i = splitPrimePowerOrder j → i = j := by
    decide +kernel
  exact h

/-- The upper-half orders with checked normal odd prime-power kernel counts
and prime-power complements. The trivial complement includes pure prime powers. -/
def cumulativeElevenNormalPrimePowerOrders : Finset ℕ :=
  {1029, 1058, 1083, 1089, 1125, 1156, 1183, 1215, 1225, 1250, 1323, 1331, 1352,
    1369, 1372, 1444, 1458, 1521, 1587, 1681, 1682, 1805, 1849, 1875, 1922, 1936}

private theorem cumulativeElevenNormalPrimePowerOrders_eq :
    cumulativeElevenNormalPrimePowerOrders = insert 1458 (univ.image splitPrimePowerOrder) := by
  decide +kernel

private theorem order1458_notMem_splitPrimePower :
    1458 ∉ univ.image splitPrimePowerOrder := by
  decide +kernel

/-- The subtotal of these upper-half orders is at most 2,699,245,486,480. -/
theorem sum_g_cumulativeElevenNormalPrimePowerOrders_le :
    ∑ n ∈ cumulativeElevenNormalPrimePowerOrders, g n ≤ 2699245486480 := by
  rw [cumulativeElevenNormalPrimePowerOrders_eq, sum_insert order1458_notMem_splitPrimePower,
    sum_image splitPrimePowerOrder_injective.injOn]
  have hrows : (∑ i : Fin splitRows.size, splitRowBound splitRows[i]) ≤ 20094090856 := by
    decide +kernel
  have hbound : (∑ i : Fin splitRows.size, g (splitPrimePowerOrder i)) ≤ 20094090856 :=
    (sum_le_sum fun i _ => g_splitRow_le i).trans hrows
  exact Nat.add_le_add g_order1458_le hbound

end Erdos1160

/-- info: 'Erdos1160.sum_g_cumulativeElevenNormalPrimePowerOrders_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sum_g_cumulativeElevenNormalPrimePowerOrders_le
