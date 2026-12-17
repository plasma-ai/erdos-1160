module

public import Erdos1160.HigmanBound
import Erdos1160.PrimeGroupCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Summing extension budgets for bounded binary kernels -/

@[expose] public section

namespace Erdos1160

private theorem g_small_binary_kernel_le {m r : ℕ} (hm : 256 ≤ m) (hr : r ≤ 54)
    (hp : FiniteCumulative m) (hpower : PowerUpperBound 56 16) :
    g (2^r) ≤ 2^12500 := by
  have hpoint (k : ℕ) (hk : 11≤k) (hkm : k<m) (v : ℕ) (hv : 0<v) (hl : v<2^k) :
      g v ≤ g (2^k) :=
    (Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨hv,hl⟩)).trans (hp k hk hkm).le
  apply (hpoint 55 (by decide) (by omega) (2^r) (Nat.two_pow_pos _) (Nat.pow_lt_pow_right (by decide) (by omega))).trans
  have hb := hpower 55 (by decide)
  have he : (16:ℝ)*2^(higmanExponent (55+1)-(55:ℝ)) ≤ (2:ℝ)^(12500:ℕ) := by
    rw [← Real.rpow_natCast (2:ℝ) 12500, show (16:ℝ) = (2:ℝ)^(4:ℝ) by norm_num,←Real.rpow_add (by norm_num : 0 < (2:ℝ))]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    norm_num [higmanExponent]
  exact_mod_cast hb.trans he

private theorem scaled_boundedBinaryKernelBudget_of_bounds {m r z e L k : ℕ}
    (hm : 7 ≤ m) (he : r+z=m) (hL : L≤2^m)
    (hg : (g (2^r):ℝ) ≤ (2:ℝ)^k)
    (hb : (g (2^z):ℝ) ≤ 16*(2:ℝ)^(higmanExponent (z+1)-(z:ℝ)))
    (hbudget : ((k:ℝ)+10)+(r:ℝ)+e ≤ higmanExponent m - higmanExponent (z+1)) :
    (55*L)*(g (2^r)*2^e*g (2^z)) ≤ g (2^m) := by
  have hL' : (L:ℝ) ≤ (2:ℝ)^m := by exact_mod_cast hL
  have hnum : (55*(L:ℝ))*((g (2^r):ℝ)*2^e*g (2^z)) ≤ g (2^m) := by
    calc
      _ ≤ (55*(2:ℝ)^m)*((2:ℝ)^(k:ℕ)*2^e*(16*(2:ℝ)^(higmanExponent (z+1)-(z:ℝ)))) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hL' (by norm_num))
          (mul_le_mul (mul_le_mul_of_nonneg_right hg (by positivity)) hb (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = (55*16:ℝ)*((2:ℝ)^m*2^(k:ℕ)*2^e*2^(higmanExponent (z+1)-(z:ℝ))) := by ac_rfl
      _ ≤ (2:ℝ)^(10:ℕ)*((2:ℝ)^m*2^(k:ℕ)*2^e*2^(higmanExponent (z+1)-(z:ℝ))) := by
        apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (2:ℝ)^(((k:ℝ)+10)+(m:ℝ)+e+(higmanExponent (z+1)-(z:ℝ))) := by
        simp only [← Real.rpow_natCast (2:ℝ), ← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
        congr 1
        push_cast
        ring
      _ ≤ (2:ℝ)^higmanExponent m := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hreal : (r:ℝ)+z=m := by exact_mod_cast he
        linarith only [hbudget,hreal]
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast hnum

/-- A single prefix comparison on all quotient orders suffices for each bounded kernel
exponent. The factor 55 reserves the entire finite sum over those exponents. -/
theorem scaled_boundedBinaryKernelBudget {m r z e L : ℕ} (hm : 256 ≤ m) (he : r+z=m)
    (hr : r≤54) (hL : L≤2^m)
    (hbudget : (12510:ℝ)+(r:ℝ)+e ≤ higmanExponent m - higmanExponent (z+1))
    (hp : FiniteCumulative m) (hpower : PowerUpperBound 56 16) :
    (55*L)*(g (2^r)*2^e*g (2^z)) ≤ g (2^m) := by
  apply scaled_boundedBinaryKernelBudget_of_bounds (k := 12500) (by omega) he hL
  · exact_mod_cast g_small_binary_kernel_le hm hr hp hpower
  · exact hpower z (by omega)
  · simpa only [Nat.cast_ofNat, show (12500:ℝ)+10=12510 by norm_num] using hbudget

/-- A binary kernel of bounded order only uses the elementary prime-power presentation
count. The sharp power hypothesis is applied at the quotient exponent. -/
theorem scaled_boundedBinaryKernelBudget_of_later_power {M C m r z e L : ℕ}
    (hm : 7 ≤ m) (he : r+z=m) (hr : r≤54) (hL : L≤2^m)
    (hbudget : (26245:ℝ)+(r:ℝ)+e ≤ higmanExponent m - higmanExponent (z+1))
    (hpower : PowerUpperBound M C) (hC : C≤16) (hM : M≤z+1) :
    (55*L)*(g (2^r)*2^e*g (2^z)) ≤ g (2^m) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply scaled_boundedBinaryKernelBudget_of_bounds (k := 26235) hm he hL
  · have hchoose : (r+1).choose 3 ≤ 26235 :=
      (Nat.choose_le_choose 3 (show r+1≤55 by omega)).trans_eq (by decide)
    have bound (j : ℕ) (hj : (r+1).choose 3 ≤ j) : (g (2^r):ℝ) ≤ (2:ℝ)^j := by
      exact_mod_cast (PrimePresentation.g_prime_pow_le (p := 2) (n := r)).trans
        (Nat.pow_le_pow_right Nat.two_pos hj)
    exact bound 26235 hchoose
  · apply (hpower z hM).trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)
  · simpa only [Nat.cast_ofNat, show (26235:ℝ)+10=26245 by norm_num] using hbudget

end Erdos1160

/-- info: 'Erdos1160.scaled_boundedBinaryKernelBudget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.scaled_boundedBinaryKernelBudget

/-- info: 'Erdos1160.scaled_boundedBinaryKernelBudget_of_later_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.scaled_boundedBinaryKernelBudget_of_later_power
