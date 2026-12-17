module

public import Erdos1160.FrattiniSylowThree
public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeNonnormalPartition
public import Erdos1160.OddPartThreeSylowSplitCount
public import Erdos1160.Reduction

import Mathlib.Tactic.Ring

/-!
# The odd-part-three tail from the linear Sylow action bound
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem sum_three_pow_le (k : ℕ) : ∑ a ∈ range (k + 1), (3 : ℕ) ^ a ≤ 2 * 3 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    omega

/-- Two dyadic growth steps control the weighted count from the normal
Sylow two case, once the number of action representatives is at most `3 ^ a`. -/
theorem mul_sum_three_pow_g_le {M C m L : ℕ} (hpower : PowerUpperBound M C)
    (hm : 8 ≤ m) (hM : M ≤ m - 1) (hbudget : L * C * C * 3 ^ (m - 2) ≤ 4 ^ (m - 2)) :
    L * (∑ a ∈ range (m - 1), 3 ^ a * g (2 ^ a)) ≤ g (2 ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega] at hM ⊢
  rw [Nat.add_sub_cancel] at hbudget
  have hweight : (∑ a ∈ range (k + 1), 3 ^ a * g (2 ^ a)) ≤ (2 * 3 ^ k) * g (2 ^ k) := by
    calc
      _ ≤ ∑ a ∈ range (k + 1), 3 ^ a * g (2 ^ k) := by
        apply sum_le_sum
        intro a ha
        exact Nat.mul_le_mul_left _ (g_pow_mono (Nat.le_of_lt_succ (mem_range.mp ha)))
      _ = (∑ a ∈ range (k + 1), 3 ^ a) * g (2 ^ k) := by rw [sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (sum_three_pow_le k)
  have hfirst := two_pow_mul_g_le hpower (k := k) (by omega) (by omega)
  have hsecond := two_pow_mul_g_le hpower (k := k + 1) (by omega) (by omega)
  have hcompare : (2 * 4 ^ k) * g (2 ^ k) ≤ C * C * g (2 ^ (k + 2)) := by
    calc
      _ = 2 ^ (k + 1) * (2 ^ k * g (2 ^ k)) := by
        rw [show (4 : ℕ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; rfl, pow_succ]
        ring
      _ ≤ 2 ^ (k + 1) * (C * g (2 ^ (k + 1))) := by gcongr
      _ = C * (2 ^ (k + 1) * g (2 ^ (k + 1))) := by ring
      _ ≤ C * (C * g (2 ^ (k + 2))) := by gcongr
      _ = _ := by ring
  refine Nat.le_of_mul_le_mul_right (c := 2 * 4 ^ k) ?_ (by positivity)
  calc
    _ ≤ L * ((2 * 3 ^ k) * g (2 ^ k)) * (2 * 4 ^ k) := by gcongr
    _ = (2 * L * 3 ^ k) * ((2 * 4 ^ k) * g (2 ^ k)) := by ring
    _ ≤ (2 * L * 3 ^ k) * (C * C * g (2 ^ (k + 2))) := by gcongr
    _ = (2 * (L * C * C * 3 ^ k)) * g (2 ^ (k + 2)) := by ring
    _ ≤ (2 * 4 ^ k) * g (2 ^ (k + 2)) := by gcongr
    _ = _ := mul_comm _ _

/-- Once satisfied, the budget comparing powers of three and four remains
satisfied at every later exponent. -/
theorem three_pow_budget_mono {A k₀ k : ℕ} (hk : k₀ ≤ k) (h : A * 3 ^ k₀ ≤ 4 ^ k₀) :
    A * 3 ^ k ≤ 4 ^ k := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)

/-- The normal Sylow two family fits the designated odd-part-three budget. -/
theorem mul_sum_normal_two_oddPart_three_le {M C m L : ℕ} (hpower : PowerUpperBound M C)
    (hm : 8 ≤ m) (hM : M ≤ m - 1) (hbudget : L * C * C * 3 ^ (m - 2) ≤ 4 ^ (m - 2)) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, gWith HasNormalSylowTwo n) ≤ g (2 ^ m) := by
  have hsum := sum_lt_pow_oddPart_eq_prime_le Nat.prime_three m (gWith HasNormalSylowTwo)
  rw [show Nat.log 2 3 = 1 by decide] at hsum
  have hpoint (a : ℕ) : gWith HasNormalSylowTwo (3 * 2 ^ a) ≤ 3 ^ a * g (2 ^ a) :=
    (normal_sylow_two_three_classes_le_of_sylow_three_order a (3 ^ a)
      (fun _ hP S => card_sylow_three_mulAut_le_three_pow hP S)).trans
      (Nat.mul_le_mul_right _ (by
        have hp : 0 < (3 : ℕ) ^ a := by positivity
        omega))
  exact (Nat.mul_le_mul_left L (hsum.trans (sum_le_sum fun a _ => hpoint a))).trans
    (mul_sum_three_pow_g_le hpower hm hM hbudget)

/-- The estimate for groups with neither Sylow subgroup normal supplies the
remaining half of the budget for the nonnormal Sylow three groups. -/
theorem nonnormal_three_bound_of_both_nonnormal {M C T : ℕ} (hpower : PowerUpperBound M C)
    (hT : 8 ≤ T) (hM : M ≤ T - 1)
    (hbudget : 32 * C * C * 3 ^ (T - 2) ≤ 4 ^ (T - 2))
    (hneither : ∀ m, T ≤ m → 32 *
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3,
        gWith (fun G => ¬ HasNormalPrime 3 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m)) :
    ∀ m, T ≤ m → 16 *
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 3, gWith (fun G => ¬ HasNormalPrime 3 G) n) ≤ g (2 ^ m) := by
  intro m hm
  exact sixteen_mul_sum_nonnormal_three_le_of_split_and_neither m
    (mul_sum_normal_two_oddPart_three_le hpower (hT.trans hm) (by omega)
      (three_pow_budget_mono (by omega) hbudget)) (hneither m hm)

end Erdos1160

/-- info: 'Erdos1160.mul_sum_three_pow_g_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_three_pow_g_le

/-- info: 'Erdos1160.nonnormal_three_bound_of_both_nonnormal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonnormal_three_bound_of_both_nonnormal
