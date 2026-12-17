module

public import Erdos1160.Reduction
public import Erdos1160.SolvableOddCoreWeight

/-!
# Weighted solvable counts at odd part nine and fifteen

Each core quotient exponent uses its own Higman gap.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem mul_sum_solvable_odd_core_weight_le {M C B m d : ℕ}
    (hpower : PowerUpperBound M C) (hM : M + d + 3 ≤ m) (hm : max 7 (d + 4) ≤ m)
    (W : ℕ → ℝ) (hW : Monotone W)
    (hgap : W (m - (d + 4)) + (Nat.clog 2 (B * C) : ℝ) + d + 1 ≤
      higmanExponent m - higmanExponent (m - (d + 4) + 1)) :
    (B : ℝ) * (∑ a ∈ range (m - 3), (2 : ℝ) ^ W (a - d) * g (2 ^ (a - d))) ≤
      g (2 ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + d + 4 := ⟨m - (d + 4), by omega⟩
  rw [show k + d + 4 - (d + 4) = k by omega] at hgap
  rw [show k + d + 4 - 3 = k + d + 1 by omega]
  have hsum : (∑ a ∈ range (k + d + 1), (2 : ℝ) ^ W (a - d) * g (2 ^ (a - d))) ≤
      2 ^ (k + d + 1) * ((2 : ℝ) ^ W k * g (2 ^ k)) := by
    calc
      _ ≤ ∑ _a ∈ range (k + d + 1), (2 : ℝ) ^ W k * g (2 ^ k) := by
        apply sum_le_sum
        intro a ha
        have hak : a - d ≤ k := by
          have := mem_range.mp ha
          omega
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hW hak)
        · exact_mod_cast g_pow_mono hak
      _ = ((k + d + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ W k * g (2 ^ k)) := by
        simp [nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        exact_mod_cast (Nat.lt_two_pow_self (n := k + d + 1)).le
  have hup := hpower k (by omega)
  have hlow := higman_lower_bound (n := k + d + 4) (by omega)
  let E := Nat.clog 2 (B * C)
  have hbudget : (B : ℝ) * C ≤ 2 ^ E := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (B * C))
  calc
    _ ≤ (B : ℝ) * (2 ^ (k + d + 1) * ((2 : ℝ) ^ W k * g (2 ^ k))) := by gcongr
    _ ≤ (B : ℝ) * (2 ^ (k + d + 1) * ((2 : ℝ) ^ W k *
        (C * (2 : ℝ) ^ (higmanExponent (k + 1) - k)))) := by gcongr
    _ = ((B : ℝ) * C) * (2 ^ (k + d + 1) *
        ((2 : ℝ) ^ W k * (2 : ℝ) ^ (higmanExponent (k + 1) - k))) := by ring
    _ ≤ (2 : ℝ) ^ E * (2 ^ (k + d + 1) *
        ((2 : ℝ) ^ W k * (2 : ℝ) ^ (higmanExponent (k + 1) - k))) := by gcongr
    _ = (2 : ℝ) ^ (higmanExponent (k + 1) + (W k + E + d + 1)) := by
      simp only [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      push_cast
      ring_nf
    _ ≤ (2 : ℝ) ^ higmanExponent (k + d + 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hgap])
    _ ≤ _ := hlow

private theorem sum_lt_pow_oddPart_eq_le_of_eight_le {q : ℕ} (hq : 8 ≤ q) (m : ℕ)
    (f : ℕ → ℕ) : (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = q, f n) ≤
      ∑ a ∈ range (m - 3), f (2 ^ a * q) := by
  have hsub : (Ico 1 (2 ^ m)).filter (fun n => oddPart n = q) ⊆
      (range (m - 3)).image (fun a => 2 ^ a * q) := by
    intro n hn
    obtain ⟨hrange, hodd⟩ := mem_filter.mp hn
    have hlt := (mem_Ico.mp hrange).2
    let a := n.factorization 2
    have heq : 2 ^ a * q = n := by simpa only [hodd] using two_pow_mul_oddPart n
    have hpow : 2 ^ (a + 3) < 2 ^ m := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left _ hq).trans_lt (heq.symm ▸ hlt)
    have ha := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    exact mem_image.mpr ⟨a, mem_range.mpr (by omega), heq⟩
  calc
    _ ≤ ∑ n ∈ (range (m - 3)).image (fun a => 2 ^ a * q), f n :=
      sum_le_sum_of_subset hsub
    _ = ∑ a ∈ range (m - 3), f (2 ^ a * q) :=
      sum_image fun _ _ _ _ h =>
        Nat.pow_right_injective (by decide : 1 < 2) (Nat.mul_right_cancel (by omega) h)

private theorem solvableNineFifteenPointwise_of_branch_budgets {D m : ℕ}
    (hweight : ∀ q ∈ ({9, 15} : Finset ℕ), ∀ a,
      gWith (fun G => Group.IsSolvable G) (2 ^ a * q) ≤
        ∑ b ∈ range 5, 2 ^ (solvableOddCoreWeight b (a - b) + D) * g (2 ^ (a - b)))
    (hbranch : ∀ b < 5,
      128 * (∑ a ∈ range (m - 3), 2 ^ (solvableOddCoreWeight b (a - b) + D) * g (2 ^ (a - b))) ≤
        g (2 ^ m)) :
    8 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ),
      gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m) := by
  classical
  let U (b a : ℕ) : ℕ := 2 ^ (solvableOddCoreWeight b (a - b) + D) * g (2 ^ (a - b))
  let Q := ∑ b ∈ range 5, ∑ a ∈ range (m - 3), U b a
  let f := gWith (fun G => Group.IsSolvable G)
  have hQ : 128 * Q ≤ 5 * g (2 ^ m) := by
    dsimp only [Q]
    rw [mul_sum]
    exact (sum_le_sum (fun b hb => hbranch b (mem_range.mp hb))).trans_eq (by simp)
  have hper (q : ℕ) (hq : q ∈ ({9, 15} : Finset ℕ)) :
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = q, f n) ≤ Q := by
    have hq8 : 8 ≤ q := by
      simp only [mem_insert, mem_singleton] at hq
      omega
    apply (sum_lt_pow_oddPart_eq_le_of_eight_le hq8 m f).trans
    dsimp only [Q]
    rw [sum_comm]
    exact sum_le_sum (fun a _ => hweight q hq a)
  have hsplit :
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ), f n) =
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 9, f n) +
      (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 15, f n) := by
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h9 : oddPart n = 9
    · simp [h9]
    by_cases h15 : oddPart n = 15
    · simp [h15]
    simp [h9, h15]
  have h9 := hper 9 (by decide)
  have h15 := hper 15 (by decide)
  change 8 * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n ∈ ({9, 15} : Finset ℕ), f n) ≤ g (2 ^ m)
  rw [hsplit]
  omega

/-- A cutoff for the five solvable core quotient weights at odd parts nine and fifteen. -/
def solvableNineFifteenKernelWeightCutoff (M C D : ℕ) : ℕ :=
  max (M + 7) (max 98 (D + Nat.clog 2 (128 * C) + 8))

/-- Pointwise extension counts at odd parts nine and fifteen fit the cumulative solvable
budget under the effective upper bound on 2-groups. The constant `D` includes the
number of quotient classes. -/
theorem solvableNineFifteenBound_of_kernel_weights {M C D : ℕ}
    (hpower : PowerUpperBound M C)
    (hweight : ∀ q ∈ ({9, 15} : Finset ℕ), ∀ a,
      gWith (fun G => Group.IsSolvable G) (2 ^ a * q) ≤
        ∑ b ∈ range 5, 2 ^ (solvableOddCoreWeight b (a - b) + D) * g (2 ^ (a - b))) :
    SolvableNineFifteenBound (solvableNineFifteenKernelWeightCutoff M C D) := by
  classical
  intro m hm
  simp only [solvableNineFifteenKernelWeightCutoff, max_le_iff] at hm
  let U (b a : ℕ) : ℕ := 2 ^ (solvableOddCoreWeight b (a - b) + D) * g (2 ^ (a - b))
  have hbranch (b : ℕ) (hb : b < 5) : 128 * (∑ a ∈ range (m - 3), U b a) ≤ g (2 ^ m) := by
    let W (k : ℕ) : ℝ := (solvableOddCoreWeight b k + D : ℕ)
    have hW : Monotone W := fun _ _ h => by
      dsimp only [W]
      exact_mod_cast Nat.add_le_add_right (solvableOddCoreWeight_mono b h) D
    let E := Nat.clog 2 (128 * C)
    let k := m - (b + 4)
    have hmk : k + b + 4 = m := by dsimp only [k]; omega
    have hg := solvableOddCoreWeight_le_higman_gap (b := b) (k := k) (E := D + E)
      (by omega) (by dsimp only [k]; omega) (by dsimp only [k, E]; omega)
    have hgap : W k + E + b + 1 ≤ higmanExponent m - higmanExponent (k + 1) := by
      rw [← hmk]
      simpa only [W, Nat.cast_add, add_assoc] using hg
    have hsum := mul_sum_solvable_odd_core_weight_le (B := 128) (m := m) (d := b)
      hpower (by omega) (by omega) W hW hgap
    dsimp only [W] at hsum
    simp only [Real.rpow_natCast, Nat.cast_ofNat] at hsum
    exact_mod_cast hsum
  exact solvableNineFifteenPointwise_of_branch_budgets hweight hbranch

private theorem mul_sum_solvable_odd_core_weight_at_boundary {C m b : ℕ}
    (hpower : PowerUpperBound 257 C) (hC : C ≤ 16) (hml : 262 ≤ m) (hmh : m ≤ 263)
    (hb : b < 5) :
    128 * (∑ a ∈ range (m - 3), 2 ^ (solvableOddCoreWeight b (a - b) + 25) * g (2 ^ (a - b))) ≤
      g (2 ^ m) := by
  let k := m - (b + 4)
  let t := max k 256
  let S := ∑ a ∈ range (m - 3), 2 ^ (solvableOddCoreWeight b (a - b) + 25) * g (2 ^ (a - b))
  have htk : k ≤ t := le_max_left _ _
  have ht : 257 ≤ t + 1 := by dsimp only [t]; omega
  have hsum : S ≤ 2 ^ 9 * (2 ^ (solvableOddCoreWeight b k + 25) * g (2 ^ t)) := by
    calc
      _ ≤ ∑ _a ∈ range (m - 3), 2 ^ (solvableOddCoreWeight b k + 25) * g (2 ^ t) := by
        apply sum_le_sum
        intro a ha
        have hak : a - b ≤ k := by
          have := mem_range.mp ha
          dsimp only [k]
          omega
        exact Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide)
            (Nat.add_le_add_right (solvableOddCoreWeight_mono b hak) 25))
          (g_pow_mono (hak.trans htk))
      _ = (m - 3) * (2 ^ (solvableOddCoreWeight b k + 25) * g (2 ^ t)) := by simp
      _ ≤ _ := by
        gcongr
        change m - 3 ≤ 512
        omega
  have hbudget : (128 : ℝ) * (C : ℝ) ≤ (2 : ℝ) ^ (11 : ℕ) := by
    exact_mod_cast (show 128 * C ≤ 2 ^ 11 by change 128 * C ≤ 2048; omega)
  have hgap : ((solvableOddCoreWeight b k + 25 : ℕ) : ℝ) + 20 +
      higmanExponent (t + 1) - (t : ℝ) ≤ higmanExponent m := by
    dsimp only [k, t]
    interval_cases m <;> interval_cases b <;>
      norm_num [solvableOddCoreWeight, higmanExponent]
  have hsumR : (S : ℝ) ≤
      (2 : ℝ) ^ (9 : ℕ) * ((2 : ℝ) ^ (solvableOddCoreWeight b k + 25 : ℕ) * g (2 ^ t)) := by
    exact_mod_cast hsum
  have hfinal : (128 : ℝ) * (S : ℝ) ≤ g (2 ^ m) := by
    calc
      _ ≤ (128 : ℝ) * ((2 : ℝ) ^ (9 : ℕ) *
          ((2 : ℝ) ^ (solvableOddCoreWeight b k + 25 : ℕ) * g (2 ^ t))) := by gcongr
      _ ≤ (128 : ℝ) * ((2 : ℝ) ^ (9 : ℕ) *
          ((2 : ℝ) ^ (solvableOddCoreWeight b k + 25 : ℕ) *
            (C * (2 : ℝ) ^ (higmanExponent (t + 1) - (t : ℝ))))) := by
        gcongr
        exact hpower t ht
      _ = (128 : ℝ) * C * ((2 : ℝ) ^ (9 : ℕ) *
          ((2 : ℝ) ^ (solvableOddCoreWeight b k + 25 : ℕ) *
            (2 : ℝ) ^ (higmanExponent (t + 1) - (t : ℝ)))) := by ring
      _ ≤ (2 : ℝ) ^ (11 : ℕ) * ((2 : ℝ) ^ (9 : ℕ) *
          ((2 : ℝ) ^ (solvableOddCoreWeight b k + 25 : ℕ) *
            (2 : ℝ) ^ (higmanExponent (t + 1) - (t : ℝ)))) := by gcongr
      _ = (2 : ℝ) ^ (((solvableOddCoreWeight b k + 25 : ℕ) : ℝ) + 20 +
          higmanExponent (t + 1) - (t : ℝ)) := by
        simp only [← Real.rpow_natCast, ← Real.rpow_add two_pos]
        push_cast
        congr 1
        ring
      _ ≤ (2 : ℝ) ^ higmanExponent m := Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast hfinal

/-- The solvable odd-nine and odd-fifteen budget starts at 262 when the
2-group estimate starts at 257 and has constant at most sixteen. -/
theorem solvableNineFifteenBound_of_kernel_weights_257 {C : ℕ}
    (hpower : PowerUpperBound 257 C) (hC : C ≤ 16)
    (hweight : ∀ q ∈ ({9, 15} : Finset ℕ), ∀ a,
      gWith (fun G => Group.IsSolvable G) (2 ^ a * q) ≤
        ∑ b ∈ range 5, 2 ^ (solvableOddCoreWeight b (a - b) + 25) * g (2 ^ (a - b))) :
    SolvableNineFifteenBound 262 := by
  intro m hm
  by_cases hlarge : 264 ≤ m
  · have hclog : Nat.clog 2 (128 * C) ≤ 11 :=
      (Nat.clog_mono_right 2 (Nat.mul_le_mul_left 128 hC)).trans (by decide)
    apply solvableNineFifteenBound_of_kernel_weights hpower hweight m
    simp only [solvableNineFifteenKernelWeightCutoff, max_le_iff]
    omega
  · exact solvableNineFifteenPointwise_of_branch_budgets hweight
      (fun b hb => mul_sum_solvable_odd_core_weight_at_boundary hpower hC hm (by omega) hb)

end Erdos1160

/-- info: 'Erdos1160.solvableNineFifteenBound_of_kernel_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvableNineFifteenBound_of_kernel_weights

/-- info: 'Erdos1160.solvableNineFifteenBound_of_kernel_weights_257' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.solvableNineFifteenBound_of_kernel_weights_257
