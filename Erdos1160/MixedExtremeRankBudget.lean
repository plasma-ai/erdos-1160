module

public import Erdos1160.HigmanBound
public import Erdos1160.RankKernelCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The low and high generator ranks covered by the mixed odd-part-three tail bound. -/
def MixedOddThreeTailRank (n d : ℕ) : Prop :=
  50 * d ≤ 9 * n ∨ 33 * n ≤ 40 * d

private theorem twice_relation_exponent_le (d t : ℕ) :
    2 * ((d + 1).choose 2 * t + d * (t ^ 2 - t) / 2) ≤ d * t * (d + t) := by
  have hd : 2 * (d + 1).choose 2 ≤ (d + 1) * d := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm 2]
    exact Nat.div_mul_le_self _ 2
  have ht := Nat.div_mul_le_self (d * (t ^ 2 - t)) 2
  have hsub : t ^ 2 - t + t = t ^ 2 :=
    Nat.sub_add_cancel (Nat.le_self_pow (by decide) t)
  have hsub' := congrArg (d * ·) hsub
  rw [mul_add] at hsub'
  nlinarith only [Nat.mul_le_mul_right t hd, ht, hsub']

private theorem mixed_rank_exponent_le {d t n A : ℕ} (hdt : d + t = n)
    (hA : 2 * A ≤ d * t * n) (hn : 512 ≤ n) (hd : MixedOddThreeTailRank n d) :
    2 * (t : ℝ) + A + n * (d : ℝ) + 2 * d + n ≤ higmanExponent (n + 3) - 2 * n := by
  have hsum : (d : ℝ) + t = n := by exact_mod_cast hdt
  have hAr : 2 * (A : ℝ) ≤ d * t * (n : ℝ) := by exact_mod_cast hA
  have hnlarge : (512 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (0 : ℝ) ≤ n := by positivity
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hcubic := mul_nonneg (sub_nonneg.mpr hnlarge) (sq_nonneg (n : ℝ))
  have hsq := mul_nonneg (sub_nonneg.mpr hnlarge) hnn
  rcases hd with hd | hd
  · have h : 50 * (d : ℝ) ≤ 9 * n := by exact_mod_cast hd
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 41 * (n : ℝ) - 50 * d by linarith)
    have hdt' : (d : ℝ) * t ≤ 369 / 2500 * (n : ℝ) ^ 2 := by
      rw [← hsum] at hprod ⊢
      nlinarith only [hprod]
    have hAc := mul_le_mul_of_nonneg_right hdt' hnn
    have hdn : (n : ℝ) * d ≤ 9 / 50 * (n : ℝ) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right h hnn]
    unfold higmanExponent
    push_cast
    nlinarith only [hAr, hAc, hdn, hsum, hcubic, hsq, hnlarge]
  · have h : 40 * (t : ℝ) ≤ 7 * n := by
      have h' : 33 * (n : ℝ) ≤ 40 * d := by exact_mod_cast hd
      linarith
    have hprod := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 33 * (n : ℝ) - 40 * t by linarith)
    have hdt' : (d : ℝ) * t ≤ 231 / 1600 * (n : ℝ) ^ 2 := by
      rw [← hsum] at hprod ⊢
      nlinarith only [hprod]
    have hAc := mul_le_mul_of_nonneg_right hdt' hnn
    have hdn : (n : ℝ) * d ≤ (n : ℝ) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ n by linarith) hnn]
    unfold higmanExponent
    push_cast
    nlinarith only [hAr, hAc, hdn, hsum, hcubic, hsq, hnlarge]

/-- The rank count multiplied by the mixed extension budget fits the Higman
exponent with room to sum over ranks and retain geometric slack. -/
theorem mixed_extreme_rank_budget_le (n d : ℕ) (hn : 512 ≤ n) (hdn : d ≤ n)
    (hd : MixedOddThreeTailRank n d) :
    ((gWith (fun N => Group.rank N = d) (2 ^ n) * 2 ^ (n * d + 2 * d + n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - 2 * n) := by
  let t := n - d
  let A := (d + 1).choose 2 * t + d * (t ^ 2 - t) / 2
  have hdt : d + t = n := Nat.add_sub_of_le hdn
  have hA : 2 * A ≤ d * t * n := hdt ▸ twice_relation_exponent_le d t
  have hcount : gWith (fun N => Group.rank N = d) (2 ^ n) ≤ 4 ^ t * 2 ^ A :=
    hdt ▸ rank_two_group_classes_le d t
  have hnat := Nat.mul_le_mul_right (2 ^ (n * d + 2 * d + n)) hcount
  have hpow : (4 : ℕ) ^ t * 2 ^ A * 2 ^ (n * d + 2 * d + n) =
      2 ^ (2 * t + A + (n * d + 2 * d + n)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add, ← pow_add]
  rw [hpow] at hnat
  calc
    _ ≤ ((2 ^ (2 * t + A + (n * d + 2 * d + n)) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ (2 * (t : ℝ) + A + n * (d : ℝ) + 2 * d + n) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      push_cast
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mixed_rank_exponent_le hdt hA hn hd)

private theorem mixed_high_rank_exponent_le {d t n A : ℕ} (hdt : d + t = n)
    (hA : 2 * A ≤ d * t * n) (hn : 253 ≤ n) (hd : 21 * n ≤ 25 * d) :
    2 * (t : ℝ) + A + n * (d : ℝ) + 2 * d + n ≤ higmanExponent (n + 3) - 12 * n := by
  have hsum : (d : ℝ) + t = n := by exact_mod_cast hdt
  have hAr : 2 * (A : ℝ) ≤ d * t * (n : ℝ) := by exact_mod_cast hA
  have hnlarge : (253 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (0 : ℝ) ≤ n := by positivity
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hcubic := mul_nonneg (sub_nonneg.mpr hnlarge) (sq_nonneg (n : ℝ))
  have hsq := mul_nonneg (sub_nonneg.mpr hnlarge) hnn
  have h : 25 * (t : ℝ) ≤ 4 * n := by
    have h' : 21 * (n : ℝ) ≤ 25 * d := by exact_mod_cast hd
    linarith
  have hprod := mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ 21 * (n : ℝ) - 25 * t by linarith)
  have hdt' : (d : ℝ) * t ≤ 84 / 625 * (n : ℝ) ^ 2 := by
    rw [← hsum] at hprod ⊢
    nlinarith only [hprod]
  have hAc := mul_le_mul_of_nonneg_right hdt' hnn
  have hdn : (n : ℝ) * d ≤ (n : ℝ) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ n by linarith) hnn]
  unfold higmanExponent
  push_cast
  nlinarith only [hAr, hAc, hdn, hsum, hcubic, hsq, hnlarge]

/-- At generator rank at least twenty-one twenty-fifths of the binary
kernel exponent, the mixed budget fits the Higman bound from exponent 253. -/
theorem mixed_high_rank_budget_253_le (n d : ℕ) (hn : 253 ≤ n) (hdn : d ≤ n)
    (hd : 21 * n ≤ 25 * d) :
    ((gWith (fun N => Group.rank N = d) (2 ^ n) * 2 ^ (n * d + 2 * d + n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - 12 * n) := by
  let t := n - d
  let A := (d + 1).choose 2 * t + d * (t ^ 2 - t) / 2
  have hdt : d + t = n := Nat.add_sub_of_le hdn
  have hA : 2 * A ≤ d * t * n := hdt ▸ twice_relation_exponent_le d t
  have hcount : gWith (fun N => Group.rank N = d) (2 ^ n) ≤ 4 ^ t * 2 ^ A :=
    hdt ▸ rank_two_group_classes_le d t
  have hnat := Nat.mul_le_mul_right (2 ^ (n * d + 2 * d + n)) hcount
  have hpow : (4 : ℕ) ^ t * 2 ^ A * 2 ^ (n * d + 2 * d + n) =
      2 ^ (2 * t + A + (n * d + 2 * d + n)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, ← pow_add, ← pow_add]
  rw [hpow] at hnat
  calc
    _ ≤ ((2 ^ (2 * t + A + (n * d + 2 * d + n)) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (2 : ℝ) ^ (2 * (t : ℝ) + A + n * (d : ℝ) + 2 * d + n) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      push_cast
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mixed_high_rank_exponent_le hdt hA hn hd)

/-- The high-rank budget from core exponent 257. -/
theorem mixed_high_rank_budget_le (n d : ℕ) (hn : 257 ≤ n) (hdn : d ≤ n)
    (hd : 21 * n ≤ 25 * d) :
    ((gWith (fun N => Group.rank N = d) (2 ^ n) * 2 ^ (n * d + 2 * d + n) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 3) - 12 * n) :=
  mixed_high_rank_budget_253_le n d (by omega) hdn hd

end Erdos1160

/-- info: 'Erdos1160.mixed_extreme_rank_budget_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_extreme_rank_budget_le

/-- info: 'Erdos1160.mixed_high_rank_budget_253_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixed_high_rank_budget_253_le
