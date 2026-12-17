module

public import Erdos1160.FifteenTail

/-!
# The first exponents of the nonsolvable odd-part-fifteen tail

Below the effective estimate for a binary kernel, monotonicity bounds
its group count by the first dyadic count where that estimate applies.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem four_mul_nonsolvable_oddPart_fifteen_prefix_coarse_le {m k : ℕ}
    (hmk : m ≤ k + 6) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 15, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      8 * 2 ^ m * g (2 ^ k) * 2 ^ (k ^ 2 / 2 + 63 * k + 2) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => oddPart n = 15
  let W := k ^ 2 / 2 + 63 * k + 2
  let f := gWith (fun G => ¬ Group.IsSolvable G)
  let B := g (2 ^ k) * 2 ^ W
  have hcard : S.card ≤ 2 ^ m := by
    calc
      _ ≤ (Ico 1 (2 ^ m)).card := card_filter_le _ _
      _ ≤ _ := Nat.card_Ico _ _ ▸ Nat.sub_le _ _
  have hbits {b L : ℕ} (hb : b ≤ k) (hL : L ≤ 63) :
      b ^ 2 / 2 + L * b + 2 ≤ W := by
    dsimp only [W]
    gcongr
  have hterm (n : ℕ) (hn : n ∈ S) : f n ≤ B + B := by
    obtain ⟨hn, hodd⟩ := mem_filter.mp hn
    let a := n.factorization 2
    have horder : n = 2 ^ a * 15 := by
      simpa only [a, hodd] using (two_pow_mul_oddPart n).symm
    have ha : 2 ^ (a + 3) < 2 ^ m := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left _ (by decide : 2 ^ 3 ≤ 15)).trans_lt
        (horder ▸ (mem_Ico.mp hn).2)
    have halt := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp ha
    have hA : a - 2 ≤ k := by omega
    have hS : a - 3 ≤ k := by omega
    have h := gWith_nonsolvable_two_pow_mul_fifteen_le_involutive_weights a
    rw [← horder] at h
    exact h.trans (Nat.add_le_add
      (Nat.mul_le_mul (g_pow_mono hA) (Nat.pow_le_pow_right (by decide) (hbits hA (by decide))))
      (Nat.mul_le_mul (g_pow_mono hS) (Nat.pow_le_pow_right (by decide) (hbits hS le_rfl))))
  calc
    _ ≤ 4 * (∑ _n ∈ S, (B + B)) := Nat.mul_le_mul_left _ (sum_le_sum hterm)
    _ = 4 * (S.card * (B + B)) := by simp
    _ ≤ 4 * (2 ^ m * (B + B)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcard)
    _ = _ := by dsimp only [B, W]; ring

private theorem four_mul_nonsolvable_oddPart_fifteen_prefix_le_of_anchor {M C m k t : ℕ}
    (hpower : PowerUpperBound M C) (hC : C ≤ 16) (hM : M ≤ k + 1)
    (hmk : m ≤ k + 6) (ht : 7 ≤ t)
    (hgap : higmanExponent (k + 1) + ((k ^ 2 / 2 + 63 * k + 2 : ℕ) : ℝ) + m - k + 7 ≤
      higmanExponent t) :
    4 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 15, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      g (2 ^ t) := by
  let S := (Ico 1 (2 ^ m)).filter fun n => oddPart n = 15
  let f := gWith (fun G => ¬ Group.IsSolvable G)
  let W := k ^ 2 / 2 + 63 * k + 2
  have hsum : (4 : ℝ) * ∑ n ∈ S, (f n : ℝ) ≤
      (8 : ℝ) * 2 ^ m * g (2 ^ k) * 2 ^ W := by
    exact_mod_cast (four_mul_nonsolvable_oddPart_fifteen_prefix_coarse_le hmk)
  have hreal : (4 : ℝ) * ∑ n ∈ S, (f n : ℝ) ≤ (g (2 ^ t) : ℝ) := by
    calc
      _ ≤ (8 : ℝ) * 2 ^ m * ((C : ℝ) * (2 : ℝ) ^ (higmanExponent (k + 1) - k)) * 2 ^ W :=
        hsum.trans (by gcongr; exact hpower k hM)
      _ ≤ (8 : ℝ) * 2 ^ m * (16 * (2 : ℝ) ^ (higmanExponent (k + 1) - k)) * 2 ^ W := by
        gcongr
        exact_mod_cast hC
      _ = (2 : ℝ) ^ (higmanExponent (k + 1) + (W : ℝ) + m - k + 7) := by
        have he : higmanExponent (k + 1) + (W : ℝ) + m - k + 7 =
            (7 : ℝ) + ((m : ℝ) + (higmanExponent (k + 1) - k) + (W : ℝ)) := by ring
        rw [he, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_add two_pos]
        simp only [Real.rpow_natCast]
        have hseven : (2 : ℝ) ^ (7 : ℝ) = 128 := by
          rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          norm_num
        rw [hseven]
        ring
      _ ≤ (2 : ℝ) ^ higmanExponent t := Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap
      _ ≤ _ := higman_lower_bound ht
  exact_mod_cast hreal

/-- All nonsolvable groups of odd part fifteen below `2 ^ 262`
fit the one-quarter budget at `2 ^ 261`. -/
theorem four_mul_nonsolvable_oddPart_fifteen_prefix_262_le {M C : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ 257) (hC : C ≤ 16) :
    4 * (∑ n ∈ Ico 1 (2 ^ 262) with oddPart n = 15, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      g (2 ^ 261) :=
  four_mul_nonsolvable_oddPart_fifteen_prefix_le_of_anchor (k := 256)
    hpower hC hM (by decide) (by decide) (by norm_num [higmanExponent])

set_option exponentiation.threshold 262 in
/-- The effective power bound starting at 256 suffices for the
nonsolvable odd-part-nine and odd-part-fifteen budget from 261 onward. -/
theorem nonsolvableNineFifteenBound_261_of_powerUpperBound {M C : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ 257) (hC : C ≤ 16) :
    NonsolvableNineFifteenBound 261 := by
  intro m hm
  by_cases hlarge : 263 ≤ m
  · exact nonsolvableNineFifteenBound_of_powerUpperBound hpower m (by omega)
  rw [sum_nonsolvable_oddPart_nine_fifteen]
  have hmpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show m ≤ 262 by omega)
  have hsub : ((Ico 1 (2 ^ m)).filter fun n => oddPart n = 15) ⊆
      ((Ico 1 (2 ^ 262)).filter fun n => oddPart n = 15) := by
    intro n hn
    obtain ⟨hn, hodd⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.trans_le hmpow⟩, hodd⟩
  exact ((Nat.mul_le_mul_left _ (sum_le_sum_of_subset hsub)).trans
    (four_mul_nonsolvable_oddPart_fifteen_prefix_262_le hpower hM hC)).trans (g_pow_mono hm)

end Erdos1160

/-- info: 'Erdos1160.nonsolvableNineFifteenBound_261_of_powerUpperBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonsolvableNineFifteenBound_261_of_powerUpperBound
