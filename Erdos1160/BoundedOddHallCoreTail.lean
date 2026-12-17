module

public import Erdos1160.BoundedOddHallCoreCount
public import Erdos1160.EventualSixFactorSupport
import Erdos1160.RelativeSmallOddArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Odd Hall subgroups of binary-core quotients on the bounded diagonals -/

@[expose] public section

open Filter Finset

namespace Erdos1160

def BoundedOddHallDiagonal (Q m n : ℕ) : Prop :=
  33 ≤ oddPart n ∧ oddPart n ≤ Q ∧ m - (n.factorization 2 + 1) ≤ 81

private theorem bounded_hall_height_gap {a t W Q : ℕ} (h₅ : 5 ≤ t) (ht : t ≤ 81)
    (ha : 9 * (W + 2 * Q + 200) ≤ a) :
    ((W + a ^ 2 + 2 * Q * a : ℕ) : ℝ) + 2 * ((a + 1 + t : ℕ) : ℝ) ≤
      higmanExponent (a + 1 + t) - higmanExponent (a + 1) := by
  have hbase := higmanExponent_add_relative_gap_ge a t h₅
  apply le_trans _ hbase
  have h₅' : (5 : ℝ) ≤ t := by exact_mod_cast h₅
  have ht' : (t : ℝ) ≤ 81 := by exact_mod_cast ht
  have ha' : 9 * ((W : ℝ) + 2 * Q + 200) ≤ a := by exact_mod_cast ha
  have ha₁ : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hx := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) a)
  have hW := mul_le_mul_of_nonneg_right ha₁ (Nat.cast_nonneg (α := ℝ) W)
  have hy := mul_le_mul_of_nonneg_left h₅' (sq_nonneg (a : ℝ))
  push_cast
  nlinarith only [hx, hW, hy, ht', ha₁]

private theorem bounded_binary_core_diagonal_order_le {M C L a Q t : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ a + 1) (hm : 7 ≤ a + 1 + t)
    (hbudget : L * C ≤ 2 ^ (a + 1 + t)) (v : ℕ) (hv : v ≤ 2 ^ Q)
    (h₅ : 5 ≤ t) (ht : t ≤ 81) (ha : 9 * (boundedOddHallCoefficient Q + 2 * Q + 200) ≤ a) :
    ∀ Z : ℕ, Z ≤ g (2 ^ a) * (boundedOddHallCoefficient Q * (2 ^ (a ^ 2) * v ^ (2 * a))) →
    L * 2 ^ (a + 1 + t) * Z ≤ g (2 ^ (a + 1 + t)) := by
  intro Z hZ
  let W := boundedOddHallCoefficient Q
  let z := W + a ^ 2 + 2 * Q * a
  let m := a + 1 + t
  have hcoef : W * (2 ^ (a ^ 2) * v ^ (2 * a)) ≤ 2 ^ z := by
    have hc := Nat.mul_le_mul_right (2 ^ (a ^ 2) * v ^ (2 * a)) (Nat.lt_two_pow_self (n := W)).le
    apply hc.trans
    have hqpow := Nat.pow_le_pow_left hv (2 * a)
    calc
      _ ≤ 2 ^ W * (2 ^ (a ^ 2) * (2 ^ Q) ^ (2 * a)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqpow)
      _ = _ := by dsimp [z]; rw [← pow_mul]; simp only [pow_add]; ring_nf
  have hcount := hZ.trans (Nat.mul_le_mul_left _ hcoef)
  have hgap := bounded_hall_height_gap h₅ ht ha
  change (z : ℝ) + 2 * (m : ℝ) ≤ higmanExponent m - higmanExponent (a + 1) at hgap
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hpow := hpower a hM
  have hp : (g (2 ^ a) : ℝ) ≤ C * (2 : ℝ) ^ higmanExponent (a + 1) := hpow.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) a])) (by positivity))
  have hcnt : (Z : ℝ) ≤ C * (2 : ℝ) ^ (higmanExponent m - 2 * m) := by
    have hn : (Z : ℝ) ≤ (g (2 ^ a) : ℝ) * (2 : ℝ) ^ z := by exact_mod_cast hcount
    calc
      _ ≤ _ := hn
      _ ≤ (C * (2 : ℝ) ^ higmanExponent (a + 1)) * (2 : ℝ) ^ z := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = C * (2 : ℝ) ^ (higmanExponent (a + 1) + (z : ℝ)) := by rw [mul_assoc, Real.rpow_add htwo, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hgap])) (by positivity)
  have hb : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hbudget
  have hh : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * (Z : ℝ) ≤ g (2 ^ m) := by
    calc
      _ ≤ L * (2 : ℝ) ^ (m : ℝ) * (C * (2 : ℝ) ^ (higmanExponent m - 2 * m)) := by gcongr
      _ = ((L : ℝ) * C) * ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (higmanExponent m - 2 * m)) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (higmanExponent m - 2 * m)) :=
        mul_le_mul_of_nonneg_right hb (by positivity)
      _ = (2 : ℝ) ^ higmanExponent m := by rw [← Real.rpow_add htwo, ← Real.rpow_add htwo]; congr 1; ring
      _ ≤ _ := higman_lower_bound hm
  rw [Real.rpow_natCast] at hh
  exact_mod_cast hh

private theorem bounded_hall_cutoff_le {A a t m M v : ℕ} (hm : M + v + A + 100 ≤ m)
    (hmt : a + 1 + t = m) (ht : t ≤ 81) : A ≤ a := by omega

open Classical in
/-- A uniform one-conjugator coefficient has vanishing relative mass on the bounded diagonals. -/
theorem eventually_mul_sum_bounded_core_diagonal_le_of_weight {M C : ℕ} (hpower : PowerUpperBound M C) (Q L : ℕ)
    (v : ℕ → ℕ) (hv : ∀ q, q ≤ Q → v q ≤ 2 ^ Q)
    (F : ℕ → FiniteGrp.{0} → Prop) (hstruct : ∀ a q, Odd q → q ≤ Q → gWith (F q) (2 ^ a * q) ≤
      g (2 ^ a) * (boundedOddHallCoefficient Q * (2 ^ (a ^ 2) * v q ^ (2 * a)))) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with BoundedOddHallDiagonal Q m n,
      gWith (F (oddPart n)) n) ≤ g (2 ^ m) := by
  classical
  filter_upwards [eventually_ge_atTop (M + L * C + 9 * (boundedOddHallCoefficient Q + 2 * Q + 200) + 100)] with m hm
  let A := 9 * (boundedOddHallCoefficient Q + 2 * Q + 200)
  change M + L * C + A + 100 ≤ m at hm
  let S := (Ico 1 (2 ^ m)).filter (BoundedOddHallDiagonal Q m)
  let f (n : ℕ) := gWith (F (oddPart n)) n
  have hcard : S.card ≤ 2 ^ m := (card_filter_le _ _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, L * 2 ^ m * f n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hI, hq33, hqQ, ht⟩ := mem_filter.mp hn
      obtain ⟨hn0, hnm⟩ := mem_Ico.mp hI
      let a := n.factorization 2
      let q := oddPart n
      let t := m - (a + 1)
      have hq := odd_oddPart (by omega : n ≠ 0)
      have hlog : 5 ≤ q.log2 := (Nat.le_log2 hq.pos.ne').mpr (by omega)
      have he : 2 ^ a * q = n := two_pow_mul_oddPart n
      have hs : a + q.log2 < m := by
        apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        rw [pow_add]
        exact ((Nat.mul_le_mul_left _ (Nat.log2_self_le hq.pos.ne')).trans_eq he).trans_lt hnm
      have hmt : a + 1 + t = m := by dsimp [t]; omega
      change t ≤ 81 at ht
      have hh := bounded_binary_core_diagonal_order_le (a := a) (Q := Q) (L := L) hpower (by omega) (by omega)
        (show L * C ≤ 2 ^ (a + 1 + t) by rw [hmt]; exact (by omega : L * C ≤ m).trans (Nat.lt_two_pow_self (n := m)).le)
        (v q) (hv q hqQ) (show 5 ≤ t by omega) ht (bounded_hall_cutoff_le hm hmt ht) _ (hstruct a q hq hqQ)
      simpa only [hmt, he, f, q] using hh
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

open Classical in
/-- A uniform one-conjugator coefficient has vanishing relative mass on the bounded diagonals. -/
theorem eventually_mul_sum_bounded_core_diagonal_le {M C : ℕ} (hpower : PowerUpperBound M C) (Q L : ℕ)
    (F : ℕ → FiniteGrp.{0} → Prop) (hstruct : ∀ a q, Odd q → q ≤ Q → gWith (F q) (2 ^ a * q) ≤
      g (2 ^ a) * (boundedOddHallCoefficient Q * (2 ^ (a ^ 2) * q ^ (2 * a)))) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with BoundedOddHallDiagonal Q m n,
      gWith (F (oddPart n)) n) ≤ g (2 ^ m) :=
  eventually_mul_sum_bounded_core_diagonal_le_of_weight hpower Q L id
    (fun _ h => h.trans (Nat.lt_two_pow_self (n := Q)).le) F hstruct

open Classical in
/-- On every bounded diagonal the odd Hall family has vanishing relative count, without any normality requirement. -/
theorem eventually_mul_sum_bounded_hall_diagonal_le {M C : ℕ} (hpower : PowerUpperBound M C) (Q L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with BoundedOddHallDiagonal Q m n,
      gWith (HasOddHallInBinaryCore (oddPart n)) n) ≤ g (2 ^ m) :=
  eventually_mul_sum_bounded_core_diagonal_le hpower Q L HasOddHallInBinaryCore
    (fun _ _ hq hqQ => gWith_bounded_odd_hall_core_le hq hqQ)

end Erdos1160
