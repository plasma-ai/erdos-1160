module

public import Erdos1160.Reduction

/-!
# Large odd-part counts bounded by a weighted complement count
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem mul_large_order_count_le {M C m L n : ℕ} {f : ℕ → ℕ}
    (hpower : PowerUpperBound M C)
    (hclasses : ∀ a b : ℕ, 17 ≤ b → Odd b → f (b * 2 ^ a) ≤ b ^ (2 * a + 2) * g (2 ^ a))
    (hm : 40 ≤ m) (hM : M + 4 ≤ m) (hbudget : L * C ≤ 2 ^ m)
    (hn : 1 ≤ n) (hnm : n < 2 ^ m) (hb : 17 ≤ oddPart n) :
    L * 2 ^ m * f n ≤ g (2 ^ m) := by
  let a := n.factorization 2
  let b := oddPart n
  let k := m - 5
  let w : ℝ := ((m - a) * (2 * a + 2) : ℕ)
  have heq : 2 ^ a * b = n := two_pow_mul_oddPart n
  have ha : a ≤ k := by
    have hb16 : (2 : ℕ) ^ 4 ≤ b := by dsimp only [b]; omega
    have hlt : 2 ^ (a + 4) < 2 ^ m := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left _ hb16).trans_lt (heq ▸ hnm)
    have hl := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    dsimp only [k]
    omega
  have hMk : M ≤ k + 1 := by dsimp [k]; omega
  have ham : a ≤ m := ha.trans (Nat.sub_le _ _)
  have hpow : 2 ^ m = 2 ^ a * 2 ^ (m - a) := by
    rw [← pow_add, Nat.add_sub_of_le ham]
  have hble : b ≤ 2 ^ (m - a) := by
    have h : 2 ^ a * b < 2 ^ a * 2 ^ (m - a) := by simpa only [heq, ← hpow] using hnm
    exact (Nat.lt_of_mul_lt_mul_left h).le
  have hw : b ^ (2 * a + 2) ≤ 2 ^ ((m - a) * (2 * a + 2)) := calc
    _ ≤ (2 ^ (m - a)) ^ (2 * a + 2) := Nat.pow_le_pow_left hble _
    _ = _ := (pow_mul _ _ _).symm
  have hc := hclasses a b hb (odd_oddPart (by omega : n ≠ 0))
  rw [mul_comm b (2 ^ a), heq] at hc
  have hcount : f n ≤ 2 ^ ((m - a) * (2 * a + 2)) * g (2 ^ k) :=
    hc.trans (Nat.mul_le_mul hw (g_pow_mono ha))
  have hcR : (f n : ℝ) ≤ (2 : ℝ) ^ w * g (2 ^ k) := by
    dsimp only [w]
    rw [Real.rpow_natCast]
    exact_mod_cast hcount
  have hbudgetR : (L : ℝ) * C ≤ (2 : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hbudget
  have hupper : (g (2 ^ k) : ℝ) ≤ C * (2 : ℝ) ^ higmanExponent (k + 1) :=
    (hpower k hMk).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ)) (sub_le_self _ (by positivity)))
      (Nat.cast_nonneg C))
  have hweight : (f n : ℝ) ≤
      (C : ℝ) * (2 : ℝ) ^ (higmanExponent (k + 1) + w) := by
    calc
      _ ≤ (2 : ℝ) ^ w * g (2 ^ k) := hcR
      _ ≤ (2 : ℝ) ^ w * (C * (2 : ℝ) ^ higmanExponent (k + 1)) :=
        mul_le_mul_of_nonneg_left hupper (by positivity)
      _ = _ := by rw [Real.rpow_add (by norm_num)]; ring
  have hJ : higmanExponent (k + 1) + w + 2 * (m : ℝ) ≤ higmanExponent m := by
    have hk1 : k + 1 = m - 4 := by dsimp [k]; omega
    have hm40 : (40 : ℝ) ≤ m := by exact_mod_cast hm
    have hm4 : 4 ≤ m := by omega
    rw [hk1]
    dsimp only [w, higmanExponent]
    push_cast [Nat.cast_sub hm4, Nat.cast_sub ham]
    nlinarith [sq_nonneg ((m : ℝ) - 2 * (a : ℝ)), (show 0 ≤ (a : ℝ) by positivity),
      mul_nonneg (show 0 ≤ (m : ℝ) by positivity) (sub_nonneg.mpr hm40)]
  have hre : (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * f n ≤ g (2 ^ m) := by
    calc
      _ ≤ (L : ℝ) * (2 : ℝ) ^ (m : ℝ) * (C * (2 : ℝ) ^ (higmanExponent (k + 1) + w)) :=
        mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = (L * C : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (higmanExponent (k + 1) + w) := by ring
      _ ≤ (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (higmanExponent (k + 1) + w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudgetR (by positivity)) (by positivity)
      _ = (2 : ℝ) ^ (higmanExponent (k + 1) + w + 2 * (m : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ)),
          ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ higmanExponent m := Real.rpow_le_rpow_of_exponent_le (by norm_num) hJ
      _ ≤ _ := higman_lower_bound (by omega)
  rw [Real.rpow_natCast] at hre
  exact_mod_cast hre

/-- A weighted complement bound pays any fixed share of the large odd-part
tail when the 2-group upper bound and the cutoff inequalities hold. -/
theorem mul_sum_large_classes_le_of_kernel_product_bound {M C m L : ℕ} {f : ℕ → ℕ}
    (hpower : PowerUpperBound M C)
    (hclasses : ∀ a b : ℕ, 17 ≤ b → Odd b → f (b * 2 ^ a) ≤ b ^ (2 * a + 2) * g (2 ^ a))
    (hm : 40 ≤ m) (hM : M + 4 ≤ m) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n, f n) ≤ g (2 ^ m) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n
  have hcount : S.card ≤ 2 ^ m :=
    (card_filter_le (Ico 1 (2 ^ m)) _).trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_left (c := 2 ^ m) _ (Nat.two_pow_pos m)
  calc
    _ = ∑ n ∈ S, L * 2 ^ m * f n := by rw [← mul_sum]; ring
    _ ≤ ∑ _ ∈ S, g (2 ^ m) := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hn', hb⟩ := mem_filter.mp hn
      obtain ⟨hn1, hnm⟩ := mem_Ico.mp hn'
      exact mul_large_order_count_le hpower hclasses hm hM hbudget hn1 hnm hb
    _ = S.card * g (2 ^ m) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_classes_le_of_kernel_product_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_classes_le_of_kernel_product_bound
