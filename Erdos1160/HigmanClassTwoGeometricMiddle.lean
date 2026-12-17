module

public import Erdos1160.HigmanClassTwoGeometric
public import Erdos1160.HigmanBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The larger exponent among the geometric bounds for a single source rank. -/
def quadraticGeometricExponent (n d : ℕ) : ℕ :=
  let k := n - d
  let D := d * (d + 1) / 2
  if 4 ≤ k then max (k * D - d * d) (k * (d * (d + 2) / 4)) else 3 * D

/-- The largest geometric exponent over all source ranks. -/
def classTwoGeometricMaximum (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (quadraticGeometricExponent n)

/-- The class-two count has a geometric bound using the largest exponent over the source ranks. -/
theorem central_elementary_square_count_le_geometric_max (n : ℕ) :
    gWith (fun G => HasCentralElementarySquares G) (2 ^ n) ≤
      32 * ((n + 1) * (n + 1)) * 2 ^ classTwoGeometricMaximum n := by
  let M := classTwoGeometricMaximum n
  have hrow (d : ℕ) (hd : d ∈ Finset.range (n + 1)) :
      quadraticInvariantKernelSum d (n - d) / glCard d ≤ 32 * (n + 1) * 2 ^ M := by
    let k := n - d
    let D := d * (d + 1) / 2
    have hrank : quadraticGeometricExponent n d ≤ M := Finset.le_sup hd
    have hdn : d ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
    have hcoeff : 16 * (d + 1) + d ≤ 32 * (n + 1) := by omega
    have hp {e : ℕ} (h : e ≤ M) : (2 : ℕ) ^ e ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) h
    by_cases hk : 4 ≤ k
    · have hM : max (k * D - d * d) (k * (d * (d + 2) / 4)) ≤ M := by
        change (if 4 ≤ k then max (k * D - d * d) (k * (d * (d + 2) / 4)) else 3 * D) ≤ M at hrank
        rwa [ite_eq_left hk] at hrank
      have h₁ := hp ((le_max_left _ _).trans hM)
      have h₂ := hp ((le_max_right _ _).trans hM)
      calc
        _ ≤ 16 * (d + 1) * 2 ^ (k * D - d * d) + d * 2 ^ (k * (d * (d + 2) / 4)) :=
          quadraticInvariantKernelSum_div_le_geometric d k hk
        _ ≤ 16 * (d + 1) * 2 ^ M + d * 2 ^ M :=
          Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂)
        _ = (16 * (d + 1) + d) * 2 ^ M := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hcoeff
    · have hM : 3 * D ≤ M := by
        change (if 4 ≤ k then max (k * D - d * d) (k * (d * (d + 2) / 4)) else 3 * D) ≤ M at hrank
        rwa [ite_eq_right hk] at hrank
      calc
        _ ≤ 4 * 2 ^ (3 * D) := quadraticInvariantKernelSum_div_le_geometric_small d k (lt_of_not_ge hk)
        _ ≤ 4 * 2 ^ M := Nat.mul_le_mul_left _ (hp hM)
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  rw [central_elementary_square_count_eq_invariantKernelSum]
  calc
    _ ≤ ∑ _d ∈ Finset.range (n + 1), 32 * (n + 1) * 2 ^ M := Finset.sum_le_sum hrow
    _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_range]; ring

private theorem high_fixed_real_exp {n d : ℝ} (hn : 25 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d * (d + 1) / 2) - d ^ 2 ≤ 2 * n ^ 3 / 27 - n ^ 2 / 8 := by
  by_cases h : n / 2 ≤ d
  · have hcubic : (n - d) * d ^ 2 / 2 ≤ 2 * n ^ 3 / 27 := by
      nlinarith only [mul_nonneg (sq_nonneg (d - 2 * n / 3)) (show 0 ≤ d + n / 3 by linarith)]
    have hquad : n * d / 2 - 3 * d ^ 2 / 2 ≤ -n ^ 2 / 8 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3 * d / 2 + n / 4 by linarith)]
    nlinarith only [hcubic, hquad]
  · have hhalf := le_of_lt (lt_of_not_ge h)
    have hfactor : 0 ≤ n * (n / 2 + d) - ((n / 2) ^ 2 + n / 2 * d + d ^ 2) := by
      nlinarith only [mul_nonneg hd (sub_nonneg.mpr hhalf), sq_nonneg n]
    have hcubic : (n - d) * d ^ 2 / 2 ≤ n ^ 3 / 16 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hhalf) hfactor]
    have hquad : n * d / 2 - 3 * d ^ 2 / 2 ≤ n ^ 2 / 24 := by
      nlinarith only [sq_nonneg (d - n / 6)]
    have hn₃ : 25 * n ^ 2 ≤ n ^ 3 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg n)]
    nlinarith only [hcubic, hquad, hn₃, sq_nonneg n]

private theorem low_fixed_real_exp {n d : ℝ} (hn : 25 ≤ n) (hd : 0 ≤ d) :
    (n - d) * (d ^ 2 / 4 + d / 2) ≤ 2 * n ^ 3 / 27 - n ^ 2 / 8 := by
  have hcubic : (n - d) * d ^ 2 / 4 ≤ n ^ 3 / 27 := by
    nlinarith only [mul_nonneg (sq_nonneg (d - 2 * n / 3)) (show 0 ≤ d + n / 3 by linarith)]
  have hquad : (n - d) * d / 2 ≤ n ^ 2 / 8 := by
    nlinarith only [sq_nonneg (d - n / 2)]
  have hn₃ : 25 * n ^ 2 ≤ n ^ 3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg n)]
  nlinarith only [hcubic, hquad, hn₃, sq_nonneg n]

private theorem small_kernel_real_exp {n d : ℝ} (hn : 25 ≤ n) (hd : 0 ≤ d) (hdn : d ≤ n) :
    3 * (d * (d + 1) / 2) ≤ 2 * n ^ 3 / 27 - n ^ 2 / 8 := by
  have hn₀ : 0 ≤ n := by linarith
  have hdn₂ : d ^ 2 ≤ n ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdn) (show 0 ≤ n + d by linarith)]
  nlinarith only [hdn, hdn₂, mul_nonneg (sub_nonneg.mpr hn) hn₀,
    mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg n), sq_nonneg n]

/-- A polynomial bound for the largest geometric exponent. -/
theorem classTwoGeometricMaximum_cast_le {n : ℕ} (hn : 25 ≤ n) :
    (classTwoGeometricMaximum n : ℝ) ≤ 2 * (n : ℝ) ^ 3 / 27 - (n : ℝ) ^ 2 / 8 := by
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (quadraticGeometricExponent n)
  have hdn : d ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
  let k := n - d
  let D := d * (d + 1) / 2
  have hnR : (25 : ℝ) ≤ n := by exact_mod_cast hn
  have hdR : (0 : ℝ) ≤ d := by positivity
  have hdnR : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hkcast : (k : ℝ) = (n : ℝ) - d := Nat.cast_sub hdn
  have hDcast : (D : ℝ) = (d : ℝ) * (d + 1) / 2 := by
    obtain ⟨q, hq⟩ := Nat.even_mul_succ_self d
    have heq : D = q := by
      change d * (d + 1) / 2 = q
      omega
    have h : (d : ℝ) * (d + 1) = (q : ℝ) + q := by exact_mod_cast hq
    rw [heq]
    linarith
  change classTwoGeometricMaximum n = quadraticGeometricExponent n d at he
  rw [he]
  change ((if 4 ≤ k then max (k * D - d * d) (k * (d * (d + 2) / 4)) else 3 * D : ℕ) : ℝ) ≤ _
  by_cases hk : 4 ≤ k
  · rw [ite_eq_left hk]
    have hnat : d * d ≤ k * D := by
      have hR : (d : ℝ) * d ≤ 4 * (D : ℝ) := by
        rw [hDcast]
        nlinarith only [hdR, sq_nonneg (d : ℝ)]
      exact (show d * d ≤ 4 * D from by exact_mod_cast hR).trans (Nat.mul_le_mul_right _ hk)
    have hhigh : ((k * D - d * d : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 3 / 27 - (n : ℝ) ^ 2 / 8 := by
      rw [Nat.cast_sub hnat, Nat.cast_mul, Nat.cast_mul, hkcast, hDcast]
      simpa only [pow_two] using high_fixed_real_exp hnR hdR
    have hlow : ((k * (d * (d + 2) / 4) : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 3 / 27 - (n : ℝ) ^ 2 / 8 := by
      have hquarter : ((d * (d + 2) / 4 : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 / 4 + d / 2 := by
        have h : ((d * (d + 2) / 4 : ℕ) : ℝ) * 4 ≤ (d : ℝ) * (d + 2) := by
          exact_mod_cast Nat.div_mul_le_self (d * (d + 2)) 4
        nlinarith only [h]
      rw [Nat.cast_mul, hkcast]
      exact (mul_le_mul_of_nonneg_left hquarter (sub_nonneg.mpr hdnR)).trans (low_fixed_real_exp hnR hdR)
    rcases le_total (k * D - d * d) (k * (d * (d + 2) / 4)) with h | h
    · simpa only [max_eq_right h] using hlow
    · simpa only [max_eq_left h] using hhigh
  · rw [ite_eq_right hk, Nat.cast_mul, hDcast]
    exact small_kernel_real_exp hnR hdR hdnR

private theorem sq_succ_le_pow_of_large (n : ℕ) (hn : 6 ≤ n) : (n + 1) * (n + 1) ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : 6 ≤ n
      · calc
          _ ≤ 2 * ((n + 1) * (n + 1)) := by nlinarith [Nat.zero_le (n * n)]
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ (ih h)
          _ = _ := by rw [pow_succ']
      · have hn' : n = 5 := by omega
        subst n
        decide +kernel

/-- The geometric contribution fits the Higman lower bound for every `n ≥ 25`. -/
theorem weighted_central_elementary_square_count_lt_from_25 {n : ℕ} (hn : 25 ≤ n) :
    2 ^ n * gWith (fun G => HasCentralElementarySquares G) (2 ^ n) < g (2 ^ (n + 2)) := by
  let M := classTwoGeometricMaximum n
  have hp : 32 * ((n + 1) * (n + 1)) ≤ 2 ^ (n + 5) := by
    calc
      _ ≤ 32 * 2 ^ n := Nat.mul_le_mul_left _ (sq_succ_le_pow_of_large n (by omega))
      _ = _ := by rw [pow_add, Nat.mul_comm]; rfl
  have hu : gWith (fun G => HasCentralElementarySquares G) (2 ^ n) ≤ 2 ^ (M + n + 5) := by
    calc
      _ ≤ 32 * ((n + 1) * (n + 1)) * 2 ^ M := central_elementary_square_count_le_geometric_max n
      _ ≤ 2 ^ (n + 5) * 2 ^ M := Nat.mul_le_mul_right _ hp
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hu' : 2 ^ n * gWith (fun G => HasCentralElementarySquares G) (2 ^ n) ≤ 2 ^ (M + 2 * n + 5) := by
    calc
      _ ≤ 2 ^ n * 2 ^ (M + n + 5) := Nat.mul_le_mul_left _ hu
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hnR : (25 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : ((M + 2 * n + 5 : ℕ) : ℝ) < higmanExponent (n + 2) := by
    have h := classTwoGeometricMaximum_cast_le hn
    unfold higmanExponent
    push_cast
    change (M : ℝ) ≤ 2 * (n : ℝ) ^ 3 / 27 - (n : ℝ) ^ 2 / 8 at h
    nlinarith only [h, hnR, mul_nonneg (sub_nonneg.mpr hnR) (show 0 ≤ (n : ℝ) by positivity)]
  have hR : (2 : ℝ) ^ (M + 2 * n + 5 : ℕ) < (g (2 ^ (n + 2)) : ℝ) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hE).trans_le (higman_lower_bound (by omega))
  exact hu'.trans_lt (by exact_mod_cast hR)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.weighted_central_elementary_square_count_lt_from_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.weighted_central_elementary_square_count_lt_from_25
