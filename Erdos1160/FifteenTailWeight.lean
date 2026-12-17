module

public import Erdos1160.NineSolvable
public import Erdos1160.Reduction

/-!
# Weighted comparisons for the nonsolvable odd-part-fifteen tail

The largest possible kernel order below `2 ^ (k + 6)` is `2 ^ k`.
Under the effective 2-group upper bound, the gap between the Higman
exponents at `k + 1` and `k + 6` controls the extension weight.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem mul_sum_oddPart_fifteen_le_of_exponent_gap {M C T d b : ℕ}
    (hpower : PowerUpperBound M C) (hM : M + d + 3 ≤ T) (hT : max 7 (d + 4) ≤ T)
    (W : ℕ → ℝ) (hW : Monotone W)
    (hgap : ∀ k, T ≤ k + d + 4 →
      W k + C + d + b + 4 ≤ higmanExponent (k + d + 4) - higmanExponent (k + 1))
    {m : ℕ} (hm : T ≤ m) :
    (2 : ℝ) ^ b * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 15,
      (2 : ℝ) ^ W (n.factorization 2 - d) * g (2 ^ (n.factorization 2 - d))) ≤
        g (2 ^ m) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, m = k + d + 4 := ⟨m - (d + 4), by omega⟩
  let S := {n ∈ Ico 1 (2 ^ (k + d + 4)) | oddPart n = 15}
  have hcard : S.card ≤ 2 ^ (k + d + 4) := by
    calc
      _ ≤ (Ico 1 (2 ^ (k + d + 4))).card := card_filter_le _ _
      _ ≤ _ := by simp [Nat.card_Ico]
  have hsum : (∑ n ∈ S, (2 : ℝ) ^ W (n.factorization 2 - d) * g (2 ^ (n.factorization 2 - d))) ≤
      2 ^ (k + d + 4) * ((2 : ℝ) ^ W k * g (2 ^ k)) := by
    calc
      _ ≤ ∑ _n ∈ S, (2 : ℝ) ^ W k * g (2 ^ k) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn, hodd⟩ := mem_filter.mp hn
        have horder : n = 2 ^ n.factorization 2 * 15 := by
          simpa only [hodd] using (two_pow_mul_oddPart n).symm
        have hpow : 2 ^ (n.factorization 2 + 3) < 2 ^ (k + d + 4) := by
          have hlt := (mem_Ico.mp hn).2
          rw [horder] at hlt
          rw [pow_add]
          exact (Nat.mul_le_mul_left _ (by decide : 2 ^ 3 ≤ 15)).trans_lt hlt
        have ha := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hpow
        have hle : n.factorization 2 - d ≤ k := by omega
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hW hle)
        · exact_mod_cast g_pow_mono hle
      _ = (S.card : ℝ) * ((2 : ℝ) ^ W k * g (2 ^ k)) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        gcongr
        exact_mod_cast hcard
  have hup := hpower k (by omega)
  have hlow := higman_lower_bound (n := k + d + 4) (by omega)
  have hC : (C : ℝ) ≤ (2 : ℝ) ^ (C : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := C)).le
  calc
    _ ≤ (2 : ℝ) ^ b * (2 ^ (k + d + 4) * ((2 : ℝ) ^ W k * g (2 ^ k))) := by gcongr
    _ ≤ (2 : ℝ) ^ b * (2 ^ (k + d + 4) * ((2 : ℝ) ^ W k *
        (C * (2 : ℝ) ^ (higmanExponent (k + 1) - k)))) := by gcongr
    _ ≤ (2 : ℝ) ^ b * (2 ^ (k + d + 4) * ((2 : ℝ) ^ W k *
        ((2 : ℝ) ^ (C : ℝ) * (2 : ℝ) ^ (higmanExponent (k + 1) - k)))) := by gcongr
    _ = (2 : ℝ) ^ (higmanExponent (k + 1) + (W k + C + d + b + 4)) := by
      simp only [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      push_cast
      ring_nf
    _ ≤ (2 : ℝ) ^ higmanExponent (k + d + 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hgap k hm])
    _ ≤ _ := hlow

private theorem nonsolvableNineFifteenBound_of_exponent_gap {M C T : ℕ}
    (hpower : PowerUpperBound M C) (hM : M + 6 ≤ T) (hT : 7 ≤ T)
    (W : ℕ → ℝ) (hW : Monotone W)
    (hweight : ∀ a,
      (gWith (fun G => ¬ Group.IsSolvable G) (2 ^ a * 15) : ℝ) ≤
        (2 : ℝ) ^ W (a - 2) * g (2 ^ (a - 2)))
    (hgap : ∀ k, T ≤ k + 6 →
      W k + C + 8 ≤ higmanExponent (k + 6) - higmanExponent (k + 1)) :
    NonsolvableNineFifteenBound T := by
  classical
  intro m hm
  rw [sum_nonsolvable_oddPart_nine_fifteen]
  let S := {n ∈ Ico 1 (2 ^ m) | oddPart n = 15}
  let f := gWith (fun G => ¬ Group.IsSolvable G)
  have hsum : (∑ n ∈ S, (f n : ℝ)) ≤
      ∑ n ∈ S, (2 : ℝ) ^ W (n.factorization 2 - 2) * g (2 ^ (n.factorization 2 - 2)) := by
    apply sum_le_sum
    intro n hn
    have hodd := (mem_filter.mp hn).2
    have horder : n = 2 ^ n.factorization 2 * 15 := by
      simpa only [hodd] using (two_pow_mul_oddPart n).symm
    have hcount := hweight (n.factorization 2)
    rw [← horder] at hcount
    exact hcount
  have hweighted := mul_sum_oddPart_fifteen_le_of_exponent_gap (d := 2) (b := 2)
    hpower (by omega) (by omega) W hW (by
      simpa only [Nat.cast_ofNat, add_assoc, show (2 : ℝ) + (2 + 4) = 8 by norm_num] using hgap) hm
  norm_num at hweighted
  have hreal : (4 : ℝ) * (∑ n ∈ S, (f n : ℝ)) ≤ g (2 ^ m) :=
    (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans hweighted
  exact_mod_cast hreal

/-- An upper bound on the nonsolvable count of each order with odd part
fifteen gives the cumulative odd-part-fifteen budget at a later cutoff. -/
theorem nonsolvableNineFifteenBound_of_weighted_count {M C L : ℕ}
    (hpower : PowerUpperBound M C)
    (hweight : ∀ a,
      gWith (fun G => ¬ Group.IsSolvable G) (2 ^ a * 15) ≤
        2 ^ ((a - 2) ^ 2 + L * (a - 2) + L) * g (2 ^ (a - 2))) :
    NonsolvableNineFifteenBound (max (M + 6) (18 * (L + C + 8) + 6)) := by
  let W (n : ℕ) : ℝ := (n ^ 2 + L * n + L : ℕ)
  apply nonsolvableNineFifteenBound_of_exponent_gap hpower (le_max_left _ _) (by omega) W
  · intro a b hab
    dsimp only [W]
    exact_mod_cast (show a ^ 2 + L * a + L ≤ b ^ 2 + L * b + L by gcongr)
  · intro a
    dsimp only [W]
    rw [Real.rpow_natCast]
    exact_mod_cast hweight a
  · intro k hk
    simp only [max_le_iff] at hk
    have hkr : 18 * ((L : ℝ) + C + 8) ≤ k := by
      exact_mod_cast (show 18 * (L + C + 8) ≤ k by omega)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have h1 := mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hkr)
    have h2 := mul_nonneg (show (0 : ℝ) ≤ (L : ℝ) + C + 8 by positivity)
      (sub_nonneg.mpr hk1)
    have h3 : 0 ≤ ((C : ℝ) + 8) * k := by positivity
    dsimp [W, higmanExponent]
    push_cast
    nlinarith only [h1, h2, h3, hk1]

/-- A half-quadratic extension weight needs only a cutoff linear in
`L + C` with coefficient two. -/
theorem nonsolvableNineFifteenBound_of_half_quadratic_weight {M C L : ℕ}
    (hpower : PowerUpperBound M C)
    (hweight : ∀ a,
      gWith (fun G => ¬ Group.IsSolvable G) (2 ^ a * 15) ≤
        2 ^ ((a - 2) ^ 2 / 2 + L * (a - 2) + L) * g (2 ^ (a - 2))) :
    NonsolvableNineFifteenBound (max (M + 6) (2 * (L + C + 8) + 6)) := by
  let W (n : ℕ) : ℝ := (n ^ 2 / 2 + L * n + L : ℕ)
  apply nonsolvableNineFifteenBound_of_exponent_gap hpower (le_max_left _ _) (by omega) W
  · intro a b hab
    dsimp only [W]
    exact_mod_cast (show a ^ 2 / 2 + L * a + L ≤ b ^ 2 / 2 + L * b + L by gcongr)
  · intro a
    dsimp only [W]
    rw [Real.rpow_natCast]
    exact_mod_cast hweight a
  · intro k hk
    simp only [max_le_iff] at hk
    have hkr : 2 * ((L : ℝ) + C + 8) ≤ k := by
      exact_mod_cast (show 2 * (L + C + 8) ≤ k by omega)
    have hk5 : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    have h1 := mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hkr)
    have h2 := mul_nonneg (show (0 : ℝ) ≤ (L : ℝ) + C + 8 by positivity)
      (sub_nonneg.mpr hk5)
    have h3 : 0 ≤ ((C : ℝ) + 8) * k := by positivity
    have hhalf : 2 * ((k ^ 2 / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast (Nat.mul_div_le (k ^ 2) 2)
    dsimp [W, higmanExponent]
    push_cast
    nlinarith only [h1, h2, h3, hhalf, hk5, show (0 : ℝ) ≤ L + C + 8 by positivity]

/-- An extension weight with separate linear and constant terms fits
the half-quadratic comparison. -/
theorem nonsolvableNineFifteenBound_of_half_quadratic_weight_with_constant {M C L D : ℕ}
    (hpower : PowerUpperBound M C)
    (hweight : ∀ a,
      gWith (fun G => ¬ Group.IsSolvable G) (2 ^ a * 15) ≤
        2 ^ ((a - 2) ^ 2 / 2 + L * (a - 2) + D) * g (2 ^ (a - 2))) :
    NonsolvableNineFifteenBound (max (M + 6) (2 * (max L D + C + 8) + 6)) := by
  apply nonsolvableNineFifteenBound_of_half_quadratic_weight hpower
  intro a
  have hlin : L * (a - 2) ≤ max L D * (a - 2) := Nat.mul_le_mul_right _ (le_max_left _ _)
  have hbits := Nat.add_le_add (Nat.add_le_add_left hlin ((a - 2) ^ 2 / 2)) (le_max_right L D)
  exact (hweight a).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hbits))

/-- The written quadratic extension weight is compatible with the effective
kernel estimate. The parameter `B` accounts for any extra fixed bits in the
weighted count. -/
theorem nonsolvableNineFifteenBound_of_written_weight {M C B : ℕ}
    (hpower : PowerUpperBound M C)
    (hweight : ∀ a,
      (gWith (fun G => ¬ Group.IsSolvable G) (2 ^ a * 15) : ℝ) ≤
        (2 : ℝ) ^ (((a - 2 : ℕ) : ℝ) ^ 2 / 2 + 13 * ((a - 2 : ℕ) : ℝ) / 4 + 4 + B) *
          g (2 ^ (a - 2))) :
    NonsolvableNineFifteenBound (max (M + 6) (max 12 (C + B + 7))) := by
  let W (n : ℕ) := (n : ℝ) ^ 2 / 2 + 13 * n / 4 + 4 + B
  apply nonsolvableNineFifteenBound_of_exponent_gap hpower (le_max_left _ _) (by omega) W
  · intro a b hab
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    dsimp [W]
    gcongr
  · exact hweight
  · intro k hk
    simp only [max_le_iff] at hk
    have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast (show 6 ≤ k by omega)
    have hkC : (C : ℝ) + B + 1 ≤ k := by
      exact_mod_cast (show C + B + 1 ≤ k by omega)
    have hsq := mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hk6)
    dsimp [W, higmanExponent]
    push_cast
    nlinarith only [hsq, hk6, hkC]

/-- The alternating and symmetric five-point fibers use their own kernel
exponents. This gives an eventual odd-part-fifteen bound without using
the larger symmetric weight on the alternating kernels. -/
theorem nonsolvableNineFifteenBound_of_two_kernel_weights {M C : ℕ}
    (hpower : PowerUpperBound M C)
    (hweight : ∀ a,
      gWith (fun G => ¬ Group.IsSolvable G) (2 ^ a * 15) ≤
        g (2 ^ (a - 2)) * 2 ^ ((a - 2) ^ 2 / 2 + 33 * (a - 2) + 2) +
        g (2 ^ (a - 3)) * 2 ^ ((a - 3) ^ 2 / 2 + 63 * (a - 3) + 2)) :
    NonsolvableNineFifteenBound (max (M + 6) (max 132 (C + 7))) := by
  classical
  let T := max (M + 6) (max 132 (C + 7))
  let W (L n : ℕ) : ℝ := (n ^ 2 / 2 + L * n + 2 : ℕ)
  have hW (L : ℕ) : Monotone (W L) := by
    intro a b hab
    dsimp only [W]
    exact_mod_cast (show a ^ 2 / 2 + L * a + 2 ≤ b ^ 2 / 2 + L * b + 2 by gcongr)
  have hhalf (k : ℕ) : 2 * ((k ^ 2 / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    exact_mod_cast (Nat.mul_div_le (k ^ 2) 2)
  have hA : ∀ k, T ≤ k + 2 + 4 →
      W 33 k + C + 2 + 3 + 4 ≤ higmanExponent (k + 2 + 4) - higmanExponent (k + 1) := by
    intro k hk
    simp only [T, max_le_iff] at hk
    have hk125 : (125 : ℝ) ≤ k := by exact_mod_cast (show 125 ≤ k by omega)
    have hkC : (C : ℝ) ≤ k := by exact_mod_cast (show C ≤ k by omega)
    have hsq := mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hk125)
    dsimp [W, higmanExponent]
    push_cast
    nlinarith only [hsq, hk125, hkC, hhalf k]
  have hS : ∀ k, T ≤ k + 3 + 4 →
      W 63 k + C + 3 + 3 + 4 ≤ higmanExponent (k + 3 + 4) - higmanExponent (k + 1) := by
    intro k hk
    simp only [T, max_le_iff] at hk
    have hk125 : (125 : ℝ) ≤ k := by exact_mod_cast (show 125 ≤ k by omega)
    have hkC : (C : ℝ) ≤ k := by exact_mod_cast (show C ≤ k by omega)
    have hsq := mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hk125)
    dsimp [W, higmanExponent]
    push_cast
    nlinarith only [hsq, hk125, hkC, hhalf k]
  have hTA : M + 2 + 3 ≤ T := by
    dsimp [T]
    omega
  have hTS : M + 3 + 3 ≤ T := by
    dsimp [T]
    omega
  have hT7 : 7 ≤ T := by
    dsimp [T]
    omega
  intro m hm
  rw [sum_nonsolvable_oddPart_nine_fifteen]
  have hAsum := mul_sum_oddPart_fifteen_le_of_exponent_gap (d := 2) (b := 3)
    hpower hTA (by simpa using hT7) (W 33) (hW 33) hA hm
  have hSsum := mul_sum_oddPart_fifteen_le_of_exponent_gap (d := 3) (b := 3)
    hpower hTS (by simpa using hT7) (W 63) (hW 63) hS hm
  let S := {n ∈ Ico 1 (2 ^ m) | oddPart n = 15}
  let f := gWith (fun G => ¬ Group.IsSolvable G)
  let u (n : ℕ) : ℝ := (2 : ℝ) ^ W 33 (n.factorization 2 - 2) *
    g (2 ^ (n.factorization 2 - 2))
  let v (n : ℕ) : ℝ := (2 : ℝ) ^ W 63 (n.factorization 2 - 3) *
    g (2 ^ (n.factorization 2 - 3))
  have hsum : (∑ n ∈ S, (f n : ℝ)) ≤ (∑ n ∈ S, u n) + ∑ n ∈ S, v n := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    have hodd := (mem_filter.mp hn).2
    have horder : n = 2 ^ n.factorization 2 * 15 := by
      simpa only [hodd] using (two_pow_mul_oddPart n).symm
    have hw := hweight (n.factorization 2)
    rw [← horder] at hw
    dsimp only [u, v, W]
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast (by simpa only [f, mul_comm] using hw)
  norm_num at hAsum hSsum
  have hAre : (8 : ℝ) * (∑ n ∈ S, u n) ≤ g (2 ^ m) := hAsum
  have hSre : (8 : ℝ) * (∑ n ∈ S, v n) ≤ g (2 ^ m) := hSsum
  have hreal : (4 : ℝ) * (∑ n ∈ S, (f n : ℝ)) ≤ g (2 ^ m) := by
    linarith only [hsum, hAre, hSre]
  exact_mod_cast hreal

end Erdos1160

/-- info: 'Erdos1160.nonsolvableNineFifteenBound_of_weighted_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonsolvableNineFifteenBound_of_weighted_count

/-- info: 'Erdos1160.nonsolvableNineFifteenBound_of_half_quadratic_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonsolvableNineFifteenBound_of_half_quadratic_weight

/-- info: 'Erdos1160.nonsolvableNineFifteenBound_of_written_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonsolvableNineFifteenBound_of_written_weight

/-- info: 'Erdos1160.nonsolvableNineFifteenBound_of_half_quadratic_weight_with_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonsolvableNineFifteenBound_of_half_quadratic_weight_with_constant

/-- info: 'Erdos1160.nonsolvableNineFifteenBound_of_two_kernel_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nonsolvableNineFifteenBound_of_two_kernel_weights
