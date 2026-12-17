module

public import Erdos1160.CrudePowerBound
public import Erdos1160.PrimeTimesSmaller
public import Erdos1160.OddParts
public import Erdos1160.PowerMonotone
public import Erdos1160.HigmanBound

/-!
# Orders with successive prime factors larger than their cofactors

A prime larger than its cofactor forces a normal Sylow subgroup. Removing
such primes one at a time gives a bound in terms of the count at the
remaining power of two. Higman's lower bound then controls the sum over
all these orders, including orders with composite odd part.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Remove odd primes that exceed the remaining cofactor until reaching `2 ^ a`. -/
inductive PrimeCofactorChain : ℕ → ℕ → Prop
  | twoPow (a : ℕ) : PrimeCofactorChain a (2 ^ a)
  | step {a p r : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hrp : r < p)
      (hr : PrimeCofactorChain a r) : PrimeCofactorChain a (p * r)

namespace PrimeCofactorChain

theorem two_pow_le {a n : ℕ} (h : PrimeCofactorChain a n) : 2 ^ a ≤ n := by
  induction h with
  | twoPow => exact le_rfl
  | @step p r hp _ _ _ ih =>
    exact ih.trans (by simpa using Nat.mul_le_mul_right r hp.one_lt.le)

theorem two_pow_square_lt {a n : ℕ} (h : PrimeCofactorChain a n) (hn : 1 < oddPart n) :
    2 ^ (a + a) < n := by
  cases h with
  | twoPow => simp [oddPart_two_pow] at hn
  | @step p r _ _ hrp hr =>
    rw [pow_add]
    exact (Nat.mul_le_mul hr.two_pow_le hr.two_pow_le).trans_lt
      (Nat.mul_lt_mul_of_pos_right hrp ((pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le hr.two_pow_le))

/-- The product of the successive cofactor weights is at most the original order. -/
theorem g_le {a n : ℕ} (h : PrimeCofactorChain a n) : g n ≤ n * g (2 ^ a) := by
  induction h with
  | twoPow =>
    exact Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  | @step p r hp _ hrp hr ih =>
    have hrpos : 0 < r := (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le hr.two_pow_le
    calc
      _ ≤ r * g r := g_prime_mul_le_of_lt hp hrpos hrp
      _ ≤ r * (r * g (2 ^ a)) := Nat.mul_le_mul_left _ ih
      _ = r * r * g (2 ^ a) := (mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrp.le)

end PrimeCofactorChain

open Classical in
/-- The total contribution of nontrivial odd parts with successive prime factors
above their cofactors fits the specified fraction of the comparison count. -/
theorem mul_sum_prime_cofactor_chain_classes_le (m L : ℕ) (hm : 20 ≤ m)
    (hL : L ^ 3 ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 1 < oddPart n ∧ ∃ a, PrimeCofactorChain a n, g n) ≤
      g (2 ^ m) := by
  let k := m / 2
  let orders := (Ico 1 (2 ^ m)).filter (fun n => 1 < oddPart n ∧ ∃ a, PrimeCofactorChain a n)
  change L * (∑ n ∈ orders, g n) ≤ g (2 ^ m)
  have hterm (n : ℕ) (hn : n ∈ orders) : g n ≤ 2 ^ m * g (2 ^ k) := by
    obtain ⟨hinterval, hlarge, a, hchain⟩ := mem_filter.mp hn
    have hnlt := (mem_Ico.mp hinterval).2
    have hpow := (hchain.two_pow_square_lt hlarge).trans hnlt
    have ha : a ≤ k := by
      have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
      dsimp [k]
      omega
    exact hchain.g_le.trans (Nat.mul_le_mul hnlt.le (g_pow_mono ha))
  have hcard : orders.card ≤ 2 ^ m := (card_filter_le _ _).trans (by simp)
  have hsum : (∑ n ∈ orders, g n) ≤ 2 ^ m * (2 ^ m * g (2 ^ k)) := by
    calc
      _ ≤ ∑ _n ∈ orders, (2 ^ m * g (2 ^ k)) := sum_le_sum hterm
      _ = orders.card * (2 ^ m * g (2 ^ k)) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have hcube : (L * (∑ n ∈ orders, g n)) ^ 3 ≤ 2 ^ (7 * m + k ^ 3) := by
    calc
      _ ≤ (L * (2 ^ m * (2 ^ m * g (2 ^ k)))) ^ 3 :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hsum) _
      _ = L ^ 3 * (2 ^ (3 * m) * (2 ^ (3 * m) * g (2 ^ k) ^ 3)) := by
        simp only [mul_pow, ← pow_mul, mul_comm m 3]
      _ ≤ 2 ^ m * (2 ^ (3 * m) * (2 ^ (3 * m) * 2 ^ (k ^ 3))) :=
        Nat.mul_le_mul hL (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (g_two_pow_cube_le k)))
      _ = _ := by
        simp only [← pow_add]
        congr 1
        omega
  have hmR : (20 : ℝ) ≤ m := by exact_mod_cast hm
  have hkR : (k : ℝ) * 2 ≤ m := by exact_mod_cast (show k * 2 ≤ m by dsimp [k]; omega)
  have hk3 : (k : ℝ) ^ 3 ≤ (m / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hm2 : 20 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmR) (Nat.cast_nonneg (α := ℝ) m)]
  have hm3 : 20 * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hmR) (sq_nonneg (m : ℝ))]
  have hexp : ((7 * m + k ^ 3 : ℕ) : ℝ) ≤ higmanExponent m * 3 := by
    push_cast
    unfold higmanExponent
    nlinarith only [hkR, hk3, hmR, hm2, hm3]
  have hreal : ((L * (∑ n ∈ orders, g n) : ℕ) : ℝ) ^ 3 ≤ (g (2 ^ m) : ℝ) ^ 3 := by
    calc
      _ ≤ (2 : ℝ) ^ (7 * m + k ^ 3 : ℕ) := by exact_mod_cast hcube
      _ = (2 : ℝ) ^ ((7 * m + k ^ 3 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (2 : ℝ) ^ (higmanExponent m * 3) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = ((2 : ℝ) ^ higmanExponent m) ^ 3 :=
        Real.rpow_mul_natCast (by norm_num) _ 3
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (higman_lower_bound (by omega)) 3
  exact_mod_cast (le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (Nat.cast_nonneg _) hreal)

/-- info: 'Erdos1160.mul_sum_prime_cofactor_chain_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul_sum_prime_cofactor_chain_classes_le

/-- In particular, all orders whose odd part is prime and larger than
their power-of-two part contribute within the same budget. -/
theorem mul_sum_prime_gt_twoPart_classes_le (m L : ℕ) (hm : 20 ≤ m) (hL : L ^ 3 ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with (oddPart n).Prime ∧ 2 ^ n.factorization 2 < oddPart n, g n) ≤
      g (2 ^ m) := by
  classical
  refine (Nat.mul_le_mul_left L (sum_le_sum_of_subset ?_)).trans
    (mul_sum_prime_cofactor_chain_classes_le m L hm hL)
  intro n hn
  obtain ⟨hinterval, hp, hlarge⟩ := mem_filter.mp hn
  have hnpos : 0 < n := (mem_Ico.mp hinterval).1
  have hpodd : oddPart n ≠ 2 := by
    obtain ⟨j, hj⟩ := odd_oddPart hnpos.ne'
    omega
  refine mem_filter.mpr ⟨hinterval, hp.one_lt, n.factorization 2, ?_⟩
  have horder : oddPart n * 2 ^ n.factorization 2 = n :=
    (Nat.mul_comm _ _).trans (two_pow_mul_oddPart n)
  exact Eq.mp (congrArg (PrimeCofactorChain (n.factorization 2)) horder)
    (PrimeCofactorChain.step hp hpodd hlarge (.twoPow _))

/-- info: 'Erdos1160.mul_sum_prime_gt_twoPart_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul_sum_prime_gt_twoPart_classes_le

end Erdos1160
