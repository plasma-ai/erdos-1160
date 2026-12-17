module

public import Erdos1160.RetainedDyadicGap
public import Erdos1160.DyadicThreeCarry
import Mathlib.Tactic.Ring

/-! # A weighted upper half for each successive cumulative comparison -/

@[expose] public section

open Finset

namespace Erdos1160

def dyadicOpenHalf (b : ℕ) : Finset ℕ := Ico (2 ^ (b + 1) + 1) (2 ^ (b + 2))

def weightedDyadicHalf (b : ℕ) (f : ℕ → ℕ) : ℕ :=
  (∑ n ∈ dyadicOpenHalf b, f n) + (∑ n ∈ (dyadicOpenHalf b).filter Even, f n) + f (3 * 2 ^ b)

theorem cumulativeWithoutPredecessor_lt_weightedDyadicHalf {b : ℕ} (hb : 0 < b)
    (hprefix : ∑ n ∈ Ico 1 (2 ^ b), g n < g (2 ^ b)) :
    cumulativeWithoutPredecessor (b + 2) < weightedDyadicHalf b g := by
  have heven : (∑ n ∈ Ico (2 ^ b + 1) (2 ^ (b + 1)), g n) ≤
      ∑ n ∈ (dyadicOpenHalf b).filter Even, g n := by
    apply sum_le_sum_of_injOn (fun n => 2 * n) (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h) ?_
      (fun n _ => g_le_g_two_mul n) (fun _ _ _ => Nat.zero_le _)
    rintro _ h
    obtain ⟨n, hn, rfl⟩ := mem_image.mp h
    obtain ⟨h₁, h₂⟩ := mem_Ico.mp hn
    have hlow := pow_succ' (2 : ℕ) b
    have hhigh : 2 ^ (b + 2) = 4 * 2 ^ b := (pow_add 2 b 2).trans (Nat.mul_comm ..)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ⟨n, by omega⟩⟩
  have hthree := two_mul_g_two_pow_le_g_three_mul_two_pow hb
  have h₁ := cumulativeWithoutPredecessor_succ (m := b + 1) (by omega)
  have h₂ := cumulativeWithoutPredecessor_succ (m := b) hb
  have h₃ := cumulative_eq_without_predecessor_add (m := b) hb
  rw [Nat.add_sub_cancel] at h₁
  change cumulativeWithoutPredecessor (b + 2) =
    cumulativeWithoutPredecessor (b + 1) + g (2 ^ b) + ∑ n ∈ dyadicOpenHalf b, g n at h₁
  unfold weightedDyadicHalf
  omega

/-- A constant per-order estimate is charged once on the upper half, once on its even orders, and once on the carry order. -/
theorem weightedDyadicHalf_le_of_rows {b c : ℕ} {f r : ℕ → ℕ}
    (hf : ∀ n ∈ dyadicOpenHalf b, f n ≤ c + r n) :
    weightedDyadicHalf b f ≤ 3 * 2 ^ b * c + weightedDyadicHalf b r := by
  let S := dyadicOpenHalf b
  have hlo := pow_succ' (2 : ℕ) b
  have hhi : 2 ^ (b + 2) = 4 * 2 ^ b := (pow_add 2 b 2).trans (Nat.mul_comm ..)
  have hpos := Nat.two_pow_pos b
  have hc : S.card ≤ 2 * 2 ^ b := by
    change (Ico (2 ^ (b + 1) + 1) (2 ^ (b + 2))).card ≤ _
    rw [Nat.card_Ico]
    omega
  have he : (S.filter Even).card < 2 ^ b := by
    have hinj : (S.filter Even).card ≤ (Ico (2 ^ b + 1) (2 ^ (b + 1))).card := by
      apply card_le_card_of_injOn (fun n : ℕ => n / 2)
      · intro n hn
        obtain ⟨hs, i, hi⟩ := mem_filter.mp hn
        obtain ⟨hl, hu⟩ := mem_Ico.mp hs
        apply mem_Ico.mpr
        change 2 ^ b + 1 ≤ n / 2 ∧ n / 2 < 2 ^ (b + 1)
        omega
      · intro x hx y hy hxy
        obtain ⟨_, i, hi⟩ := mem_filter.mp hx
        obtain ⟨_, j, hj⟩ := mem_filter.mp hy
        change x / 2 = y / 2 at hxy
        omega
    rw [Nat.card_Ico] at hinj
    omega
  have ht : 3 * 2 ^ b ∈ S := mem_Ico.mpr ⟨by omega, by omega⟩
  have hs (T : Finset ℕ) (hT : T ⊆ S) : ∑ n ∈ T, f n ≤ T.card * c + ∑ n ∈ T, r n := by
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] using sum_le_sum (s := T) (fun n hn => hf n (hT hn))
  have hc' := Nat.mul_le_mul_right c (show S.card + (S.filter Even).card + 1 ≤ 3 * 2 ^ b by omega)
  simp only [Nat.add_mul, Nat.one_mul] at hc'
  change (∑ n ∈ S, f n) + (∑ n ∈ S.filter Even, f n) + f (3 * 2 ^ b) ≤
    3 * 2 ^ b * c + ((∑ n ∈ S, r n) + (∑ n ∈ S.filter Even, r n) + r (3 * 2 ^ b))
  have h₁ := hs S (Subset.rfl)
  have h₂ := hs (S.filter Even) (filter_subset ..)
  have h₃ := hf _ ht
  omega

end Erdos1160

/-- info: 'Erdos1160.weightedDyadicHalf_le_of_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.weightedDyadicHalf_le_of_rows
