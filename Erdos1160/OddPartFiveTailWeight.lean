module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.Reduction

/-!
# Weighted counts for two nonnormal Sylow subgroups at prime odd part

The two kernel weights use different shifts in the power of two.
Each weight uses the Higman gap from its own kernel exponent.
-/

@[expose] public section

open Finset

namespace Erdos1160

private theorem twice_mul_sum_oddPart_prime_kernel_weight_le {M C B m d ell : ℕ}
    (hpower : PowerUpperBound M C) (hM : M + d + ell ≤ m) (hm : max 7 (d + ell + 1) ≤ m)
    (W : ℕ → ℝ) (hW : Monotone W)
    (hgap : W (m - (d + ell + 1)) + (Nat.clog 2 (2 * B * C) : ℝ) + d + 1 ≤
      higmanExponent m - higmanExponent (m - (d + ell + 1) + 1)) :
    (2 * (B : ℝ)) * (∑ a ∈ range (m - ell), (2 : ℝ) ^ W (a - d) * g (2 ^ (a - d))) ≤
      g (2 ^ m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + d + ell + 1 := ⟨m - (d + ell + 1), by omega⟩
  rw [show k + d + ell + 1 - (d + ell + 1) = k by omega] at hgap
  rw [show k + d + ell + 1 - ell = k + d + 1 by omega]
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
  have hlow := higman_lower_bound (n := k + d + ell + 1) (by omega)
  let E := Nat.clog 2 (2 * B * C)
  have hbudget : (2 : ℝ) * B * C ≤ 2 ^ E := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (2 * B * C))
  calc
    _ ≤ (2 * (B : ℝ)) * (2 ^ (k + d + 1) * ((2 : ℝ) ^ W k * g (2 ^ k))) := by gcongr
    _ ≤ (2 * (B : ℝ)) * (2 ^ (k + d + 1) * ((2 : ℝ) ^ W k *
        (C * (2 : ℝ) ^ (higmanExponent (k + 1) - k)))) := by gcongr
    _ = (2 * (B : ℝ) * C) * (2 ^ (k + d + 1) *
        ((2 : ℝ) ^ W k * (2 : ℝ) ^ (higmanExponent (k + 1) - k))) := by ring
    _ ≤ (2 : ℝ) ^ E * (2 ^ (k + d + 1) *
        ((2 : ℝ) ^ W k * (2 : ℝ) ^ (higmanExponent (k + 1) - k))) := by gcongr
    _ = (2 : ℝ) ^ (higmanExponent (k + 1) + (W k + E + d + 1)) := by
      simp only [← Real.rpow_natCast, ← Real.rpow_add two_pos]
      push_cast
      ring_nf
    _ ≤ (2 : ℝ) ^ higmanExponent (k + d + ell + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hgap])
    _ ≤ _ := hlow

private theorem mul_sum_oddPart_prime_neither_le_of_log_gap {p M C B m ell : ℕ}
    (hp : p.Prime) (hlog : ell ≤ Nat.log 2 p) (hpower : PowerUpperBound M C)
    (hM : M + ell + 2 ≤ m) (hm : max 7 (ell + 3) ≤ m)
    (W₁ W₂ : ℕ → ℝ) (hW₁ : Monotone W₁) (hW₂ : Monotone W₂)
    (hgap₁ : W₁ (m - (ell + 2)) + (Nat.clog 2 (2 * B * C) : ℝ) + 1 + 1 ≤
      higmanExponent m - higmanExponent (m - (ell + 2) + 1))
    (hgap₂ : W₂ (m - (ell + 3)) + (Nat.clog 2 (2 * B * C) : ℝ) + 2 + 1 ≤
      higmanExponent m - higmanExponent (m - (ell + 3) + 1))
    (hweight : ∀ a,
      (gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) (p * 2 ^ a) : ℝ) ≤
        (2 : ℝ) ^ W₁ (a - 1) * g (2 ^ (a - 1)) + (2 : ℝ) ^ W₂ (a - 2) * g (2 ^ (a - 2))) :
    B * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = p,
      gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) := by
  have hshift₁ : 1 + ell + 1 = ell + 2 := by omega
  have hshift₂ : 2 + ell + 1 = ell + 3 := by omega
  have hD := twice_mul_sum_oddPart_prime_kernel_weight_le (B := B) (m := m) (d := 1) (ell := ell)
    hpower (by omega) (by omega) W₁ hW₁ (by simpa only [hshift₁, Nat.cast_one] using hgap₁)
  have hF := twice_mul_sum_oddPart_prime_kernel_weight_le (B := B) (m := m) (d := 2) (ell := ell)
    hpower (by omega) (by omega) W₂ hW₂ (by simpa only [hshift₂, Nat.cast_ofNat] using hgap₂)
  let f := gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G)
  have hsub : range (m - Nat.log 2 p) ⊆ range (m - ell) :=
    range_subset_range.mpr (Nat.sub_le_sub_left hlog m)
  have hindex := (sum_lt_pow_oddPart_eq_prime_le hp m f).trans
    (sum_le_sum_of_subset (f := fun a => f (p * 2 ^ a)) hsub)
  have hindexR : (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = p, (f n : ℝ)) ≤
      ∑ a ∈ range (m - ell), (f (p * 2 ^ a) : ℝ) := by exact_mod_cast hindex
  have hweightR : (∑ a ∈ range (m - ell), (f (p * 2 ^ a) : ℝ)) ≤
      (∑ a ∈ range (m - ell), (2 : ℝ) ^ W₁ (a - 1) * g (2 ^ (a - 1))) +
      ∑ a ∈ range (m - ell), (2 : ℝ) ^ W₂ (a - 2) * g (2 ^ (a - 2)) := by
    rw [← sum_add_distrib]
    exact sum_le_sum (fun a _ => hweight a)
  have hs := mul_le_mul_of_nonneg_left (hindexR.trans hweightR) (show (0 : ℝ) ≤ B by positivity)
  have hfinal : (B : ℝ) * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = p, (f n : ℝ)) ≤ g (2 ^ m) := by
    linarith only [hs, hD, hF]
  exact_mod_cast hfinal

/-- A cutoff for the two kernel weights at any prime odd part at least five with budget factor
`B`. The logarithm accounts for the constant from the power bound and
the split of the budget between the fibers. -/
def oddPartPrimeKernelWeightCutoff (M C B L₁ D₁ L₂ D₂ : ℕ) : ℕ :=
  let E := Nat.clog 2 (2 * B * C)
  max (max 7 (M + 4))
    (max (4 + max (6 * L₁) ((3 * (D₁ + E + 4) + 1) / 2))
      (5 + max ((36 * L₂ + 4) / 5) ((9 * (D₂ + E + 4) + 15) / 16)))

/-- With the two stated pointwise kernel weights and the effective
2-group upper bound, the groups at prime odd part at least five with neither Sylow
subgroup normal fit the prescribed budget. -/
theorem mul_sum_oddPart_prime_neither_le_of_kernel_weights
    {p M C B L₁ D₁ L₂ D₂ m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpower : PowerUpperBound M C)
    (hweight : ∀ a,
      gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) (p * 2 ^ a) ≤
        2 ^ ((a - 1) ^ 2 / 2 + L₁ * (a - 1) + D₁) * g (2 ^ (a - 1)) +
        2 ^ (3 * (a - 2) ^ 2 / 4 + L₂ * (a - 2) + D₂) * g (2 ^ (a - 2)))
    (hm : oddPartPrimeKernelWeightCutoff M C B L₁ D₁ L₂ D₂ ≤ m) :
    B * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = p,
      gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) := by
  classical
  let E := Nat.clog 2 (2 * B * C)
  let W₁ (k : ℕ) : ℝ := (k ^ 2 / 2 + L₁ * k + D₁ : ℕ)
  let W₂ (k : ℕ) : ℝ := (3 * k ^ 2 / 4 + L₂ * k + D₂ : ℕ)
  have hW₁ : Monotone W₁ := by
    intro a b hab
    dsimp only [W₁]
    exact_mod_cast (show a ^ 2 / 2 + L₁ * a + D₁ ≤ b ^ 2 / 2 + L₁ * b + D₁ by gcongr)
  have hW₂ : Monotone W₂ := by
    intro a b hab
    dsimp only [W₂]
    exact_mod_cast (show 3 * a ^ 2 / 4 + L₂ * a + D₂ ≤ 3 * b ^ 2 / 4 + L₂ * b + D₂ by gcongr)
  simp only [oddPartPrimeKernelWeightCutoff, max_le_iff] at hm
  have hshift₁ : m - 4 + 4 = m := by omega
  have hshift₂ : m - 5 + 5 = m := by omega
  have hgap₁ : W₁ (m - 4) + E + 1 + 1 ≤ higmanExponent m - higmanExponent (m - 4 + 1) := by
    let k := m - 4
    have hkL : 6 * (L₁ : ℝ) ≤ k := by
      exact_mod_cast (show 6 * L₁ ≤ k by dsimp only [k]; omega)
    have hkD : 3 * ((D₁ : ℝ) + E + 4) ≤ 2 * k := by
      exact_mod_cast (show 3 * (D₁ + E + 4) ≤ 2 * k by dsimp only [k, E]; omega)
    have hquad := mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hkL)
    have hhalf : 2 * ((k ^ 2 / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast (Nat.mul_div_le (k ^ 2) 2)
    rw [← hshift₁]
    change W₁ k + E + 1 + 1 ≤ higmanExponent (k + 4) - higmanExponent (k + 1)
    dsimp only [W₁, higmanExponent]
    push_cast
    nlinarith only [hquad, hkD, hhalf]
  have hgap₂ : W₂ (m - 5) + E + 2 + 1 ≤ higmanExponent m - higmanExponent (m - 5 + 1) := by
    let k := m - 5
    have hkL : 36 * (L₂ : ℝ) ≤ 5 * k := by
      exact_mod_cast (show 36 * L₂ ≤ 5 * k by dsimp only [k]; omega)
    have hkD : 9 * ((D₂ : ℝ) + E + 4) ≤ 16 * k := by
      exact_mod_cast (show 9 * (D₂ + E + 4) ≤ 16 * k by dsimp only [k, E]; omega)
    have hquad := mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hkL)
    have hthreeQuarters : 4 * ((3 * k ^ 2 / 4 : ℕ) : ℝ) ≤ 3 * (k : ℝ) ^ 2 := by
      exact_mod_cast (Nat.mul_div_le (3 * k ^ 2) 4)
    rw [← hshift₂]
    change W₂ k + E + 2 + 1 ≤ higmanExponent (k + 5) - higmanExponent (k + 1)
    dsimp only [W₂, higmanExponent]
    push_cast
    nlinarith only [hquad, hkD, hthreeQuarters]
  have hlog : 2 ≤ Nat.log 2 p :=
    Nat.le_log_of_pow_le (by decide) (show 2 ^ 2 ≤ p by omega)
  apply mul_sum_oddPart_prime_neither_le_of_log_gap (ell := 2) hp hlog hpower
    (by omega) (by omega) W₁ W₂ hW₁ hW₂ hgap₁ hgap₂
  intro a
  dsimp only [W₁, W₂]
  rw [Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast hweight a

/-- At odd parts with binary logarithm three, the first and second kernel
weights fit the larger gaps at shifts five and six. -/
theorem mul_sum_oddPart_prime_neither_le_of_log_eq_three
    {p M C B m : ℕ} (hp : p.Prime) (hlog : Nat.log 2 p = 3)
    (hpower : PowerUpperBound M C)
    (hweight : ∀ a,
      gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) (p * 2 ^ a) ≤
        2 ^ ((a - 1) ^ 2 / 2 + 17 * (a - 1) + 3) * g (2 ^ (a - 1)) +
        2 ^ (3 * (a - 2) ^ 2 / 4 + 57 * (a - 2) + 9) * g (2 ^ (a - 2)))
    (hM : M + 5 ≤ m) (hm : max 206 (Nat.clog 2 (2 * B * C) + 6) ≤ m) :
    B * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = p,
      gWith (fun G => ¬ HasNormalPrime p G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) := by
  let E := Nat.clog 2 (2 * B * C)
  let W₁ (k : ℕ) : ℝ := (k ^ 2 / 2 + 17 * k + 3 : ℕ)
  let W₂ (k : ℕ) : ℝ := (3 * k ^ 2 / 4 + 57 * k + 9 : ℕ)
  have hW₁ : Monotone W₁ := by
    intro a b hab
    dsimp only [W₁]
    exact_mod_cast (show a ^ 2 / 2 + 17 * a + 3 ≤ b ^ 2 / 2 + 17 * b + 3 by gcongr)
  have hW₂ : Monotone W₂ := by
    intro a b hab
    dsimp only [W₂]
    exact_mod_cast (show 3 * a ^ 2 / 4 + 57 * a + 9 ≤ 3 * b ^ 2 / 4 + 57 * b + 9 by gcongr)
  simp only [max_le_iff] at hm
  have hgap₁ : W₁ (m - 5) + E + 1 + 1 ≤ higmanExponent m - higmanExponent (m - 5 + 1) := by
    let k := m - 5
    have hshift : k + 5 = m := by dsimp only [k]; omega
    have hk : (200 : ℝ) ≤ k := by exact_mod_cast (show 200 ≤ k by dsimp only [k]; omega)
    have hE : (E : ℝ) ≤ k := by exact_mod_cast (show E ≤ k by dsimp only [k, E]; omega)
    have hp := mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hk)
    have hhalf : 2 * ((k ^ 2 / 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast Nat.mul_div_le (k ^ 2) 2
    rw [← hshift]
    change W₁ k + E + 1 + 1 ≤ higmanExponent (k + 5) - higmanExponent (k + 1)
    dsimp only [W₁, higmanExponent]
    push_cast
    nlinarith only [hk, hE, hp, hhalf]
  have hgap₂ : W₂ (m - 6) + E + 2 + 1 ≤ higmanExponent m - higmanExponent (m - 6 + 1) := by
    let k := m - 6
    have hshift : k + 6 = m := by dsimp only [k]; omega
    have hk : (200 : ℝ) ≤ k := by exact_mod_cast (show 200 ≤ k by dsimp only [k]; omega)
    have hE : (E : ℝ) ≤ k := by exact_mod_cast (show E ≤ k by dsimp only [k, E]; omega)
    have hp := mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hk)
    have hthreeQuarters : 4 * ((3 * k ^ 2 / 4 : ℕ) : ℝ) ≤ 3 * (k : ℝ) ^ 2 := by
      exact_mod_cast Nat.mul_div_le (3 * k ^ 2) 4
    rw [← hshift]
    change W₂ k + E + 2 + 1 ≤ higmanExponent (k + 6) - higmanExponent (k + 1)
    dsimp only [W₂, higmanExponent]
    push_cast
    nlinarith only [hk, hE, hp, hthreeQuarters]
  apply mul_sum_oddPart_prime_neither_le_of_log_gap (ell := 3) hp hlog.ge hpower
    hM (by omega) W₁ W₂ hW₁ hW₂ hgap₁ hgap₂
  intro a
  dsimp only [W₁, W₂]
  rw [Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast hweight a

/-- The prime kernel weight cutoff at odd part five. -/
abbrev oddPartFiveKernelWeightCutoff := oddPartPrimeKernelWeightCutoff

/-- The two kernel weights give the prescribed budget at odd part five. -/
theorem mul_sum_oddPart_five_neither_le_of_kernel_weights
    {M C B L₁ D₁ L₂ D₂ m : ℕ}
    (hpower : PowerUpperBound M C)
    (hweight : ∀ a,
      gWith (fun G => ¬ HasNormalPrime 5 G ∧ ¬ HasNormalSylowTwo G) (5 * 2 ^ a) ≤
        2 ^ ((a - 1) ^ 2 / 2 + L₁ * (a - 1) + D₁) * g (2 ^ (a - 1)) +
        2 ^ (3 * (a - 2) ^ 2 / 4 + L₂ * (a - 2) + D₂) * g (2 ^ (a - 2)))
    (hm : oddPartFiveKernelWeightCutoff M C B L₁ D₁ L₂ D₂ ≤ m) :
    B * (∑ n ∈ Ico 1 (2 ^ m) with oddPart n = 5,
      gWith (fun G => ¬ HasNormalPrime 5 G ∧ ¬ HasNormalSylowTwo G) n) ≤ g (2 ^ m) :=
  mul_sum_oddPart_prime_neither_le_of_kernel_weights Nat.prime_five le_rfl hpower hweight hm

end Erdos1160

/-- info: 'Erdos1160.mul_sum_oddPart_five_neither_le_of_kernel_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_oddPart_five_neither_le_of_kernel_weights

/-- info: 'Erdos1160.mul_sum_oddPart_prime_neither_le_of_kernel_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_oddPart_prime_neither_le_of_kernel_weights

/-- info: 'Erdos1160.mul_sum_oddPart_prime_neither_le_of_log_eq_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_oddPart_prime_neither_le_of_log_eq_three
