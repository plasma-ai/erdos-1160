module

public import Erdos1160.InductiveSplitKernelWindow
public import Erdos1160.InductiveSmallCenterKernelWindow
import Erdos1160.PrimeGroupCode
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting small binary kernels with a later power bound -/

public section

namespace Erdos1160

private theorem g_two_pow_le_elementary_cubic {r : ℕ} (hr : 55 ≤ r) :
    (g (2^r) : ℝ) ≤ (2 : ℝ)^((r:ℝ)^3/6) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcount : (g (2^r) : ℝ) ≤ (2 : ℝ)^((r+1).choose 3) := by
    exact_mod_cast (PrimePresentation.g_prime_pow_le (p := 2) (n := r))
  have hnat : 6*(r+1).choose 3 = (r-1)*(r*(r+1)) := by
    calc
      _ = (r+1).descFactorial 3 := by rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
      _ = _ := by
        rw [show (3:ℕ) = 2+1 by rfl, Nat.descFactorial_succ,
          show (2:ℕ) = 1+1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
        rw [show r+1-2=r-1 by omega, Nat.add_sub_cancel]
  have heq : (6:ℝ)*((r+1).choose 3 : ℕ) = (((r-1)*(r*(r+1)) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast [Nat.cast_sub (show 1 ≤ r by omega)] at heq
  apply hcount.trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [heq,Nat.cast_nonneg (α := ℝ) r])

private theorem later_higman_gap_le_cubic (z : ℕ) :
    higmanExponent (z+1)-(z:ℝ) ≤ (2:ℝ)/27*(z:ℝ)^3 := by
  unfold higmanExponent
  push_cast
  nlinarith only [sq_nonneg (z:ℝ),Nat.cast_nonneg (α := ℝ) z]

/-- A fixed-order count can use the elementary cubic bound for the kernel and
apply the later sharp power bound only to the quotient. -/
theorem scaled_le_of_binary_kernel_and_later_quotient_bound {M C m r z v e W bits F : ℕ}
    (hr : 55 ≤ r) (hm : r+z=m) (hz : 11 ≤ z) (hv : 0 < v) (hvz : v ≤ 2^z)
    (hweight : 16*W ≤ 2^bits) (hp : FinitePointwise m) (hpower : PowerUpperBound M C)
    (hC : C ≤ 16) (hM : M ≤ z+1)
    (hcount : F ≤ g (2^r)*(g v*2^e))
    (hgap : (r:ℝ)^3/6+(higmanExponent (z+1)-(z:ℝ))+(e:ℝ)+(bits:ℝ) ≤ higmanExponent m) :
    W*F ≤ g (2^m) := by
  have hg : g v ≤ g (2^z) := by
    rcases lt_or_eq_of_le hvz with h | h
    · exact hp z hz (by omega) v hv h
    · rw [h]
  have hgz : (g (2^z) : ℝ) ≤ 16*(2:ℝ)^(higmanExponent (z+1)-(z:ℝ)) :=
    (hpower z hM).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity))
  have hcost := hcount.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg))
  have hF : (F:ℝ) ≤ (2:ℝ)^((r:ℝ)^3/6)*(16*(2:ℝ)^((higmanExponent (z+1)-(z:ℝ)))*2^e) := by
    apply (show (F:ℝ) ≤ (g (2^r):ℝ)*((g (2^z):ℝ)*2^e) by exact_mod_cast hcost).trans
    exact mul_le_mul_of_nonneg (g_two_pow_le_elementary_cubic hr)
      (mul_le_mul_of_nonneg_right hgz (by positivity))
      (by positivity) (by positivity)
  have hweight' : (16:ℝ)*W ≤ (2:ℝ)^bits := by exact_mod_cast hweight
  have hh : (W:ℝ)*(F:ℝ) ≤ g (2^m) := by
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hF (by positivity)
      _ = (16*(W:ℝ))*(2:ℝ)^((r:ℝ)^3/6)*2^((higmanExponent (z+1)-(z:ℝ)))*2^e := by ring
      _ ≤ (2:ℝ)^bits*(2:ℝ)^((r:ℝ)^3/6)*2^((higmanExponent (z+1)-(z:ℝ)))*2^e := by gcongr
      _ = (2:ℝ)^((r:ℝ)^3/6+(higmanExponent (z+1)-(z:ℝ))+e+bits) := by
        simp only [← Real.rpow_natCast (2:ℝ),← Real.rpow_add (by norm_num : 0 < (2:ℝ))]
        congr 1
        ring
      _ ≤ (2:ℝ)^higmanExponent m := Real.rpow_le_rpow_of_exponent_le (by norm_num) hgap
      _ ≤ _ := higman_lower_bound (by omega)
  exact_mod_cast hh

private theorem later_split_binary_gap {r z : ℕ} (hr : 55 ≤ r) (hz : 4*r ≤ z) :
    (r:ℝ)^3/6+(2:ℝ)/27*(z:ℝ)^3+((r^2*z : ℕ):ℝ)+3*((r:ℝ)+z) ≤ higmanExponent (r+z) := by
  have hR : (55:ℝ) ≤ r := by exact_mod_cast hr
  have hZ : 4*(r:ℝ) ≤ z := by exact_mod_cast hz
  have hzr := Nat.cast_nonneg (α := ℝ) z
  have hrr := Nat.cast_nonneg (α := ℝ) r
  have h₁ := mul_nonneg (mul_nonneg hrr hzr) (sub_nonneg.mpr hZ)
  have h₂ := mul_nonneg hrr (mul_nonneg (sub_nonneg.mpr hZ) (show (0:ℝ) ≤ z+4*r by positivity))
  have h₃ := mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg (z:ℝ))
  have h₄ := mul_nonneg (sub_nonneg.mpr hZ) (show (0:ℝ) ≤ 9*(z:ℝ)+4*r by positivity)
  have h₅ := mul_nonneg hzr (show (0:ℝ) ≤ (z:ℝ)-220 by linarith only [hR,hZ])
  unfold higmanExponent
  push_cast
  nlinarith only [hR,hZ,h₁,h₂,h₃,h₄,h₅,hzr]

private theorem later_small_center_gap {r c z : ℕ} (hr : 55 ≤ r) (hz : 8*r ≤ z) (hc : 8*c ≤ r) :
    (r:ℝ)^3/6+(2:ℝ)/27*(z:ℝ)^3+((r^2*z+c*(z+1).choose 2 : ℕ):ℝ)+3*((r:ℝ)+z) ≤ higmanExponent (r+z) := by
  have hR : (55:ℝ) ≤ r := by exact_mod_cast hr
  have hZ : 8*(r:ℝ) ≤ z := by exact_mod_cast hz
  have hC : 8*(c:ℝ) ≤ r := by exact_mod_cast hc
  have hzr := Nat.cast_nonneg (α := ℝ) z
  have hrr := Nat.cast_nonneg (α := ℝ) r
  have he : ((c*(z+1).choose 2 : ℕ):ℝ) ≤ (r:ℝ)*((z:ℝ)+1)*(z:ℝ)/16 := by
    rw [Nat.cast_mul,Nat.cast_choose_two]
    push_cast
    have h := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (z:ℝ)+1 by positivity) hzr) (sub_nonneg.mpr hC)
    nlinarith only [h]
  have h₁ := mul_nonneg (mul_nonneg hrr hzr) (sub_nonneg.mpr hZ)
  have h₂ := mul_nonneg hrr (mul_nonneg (sub_nonneg.mpr hZ) (show (0:ℝ) ≤ z+8*r by positivity))
  have h₃ := mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg (z:ℝ))
  have h₄ := mul_nonneg (sub_nonneg.mpr hZ) (show (0:ℝ) ≤ 17*(z:ℝ)+8*r by positivity)
  have h₅ := mul_nonneg hzr (show (0:ℝ) ≤ (z:ℝ)-440 by linarith only [hR,hZ])
  have h₆ := mul_nonneg hzr (sub_nonneg.mpr hZ)
  unfold higmanExponent
  push_cast at he ⊢
  nlinarith only [he,hR,hZ,h₁,h₂,h₃,h₄,h₅,h₆,hzr]

private theorem later_kernel_row_weight {m L : ℕ} (hL : 256*L ≤ 2^m) :
    16*(L*2^(2*m)) ≤ 2^(3*m) := by
  rw [← mul_assoc, show 3*m=m+2*m by omega, pow_add]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Complemented kernels can use a power bound beginning above the kernel exponent. -/
theorem scaled_gWith_splitBinaryOrders_le_of_later_power {M C m r z v n L : ℕ}
    (hm : r+z=m) (hr : 55 ≤ r) (hz : 4*r ≤ z) (hv : 0 < v) (hvz : v ≤ 2^z)
    (hL : 256*L ≤ 2^m) (hp : FinitePointwise m) (hpower : PowerUpperBound M C)
    (hC : C ≤ 16) (hM : M ≤ z+1) :
    L*2^(2*m)*gWith (HasSplitBinaryOrders r v) n ≤ g (2^m) :=
  scaled_le_of_binary_kernel_and_later_quotient_bound hr hm (by omega) hv hvz (later_kernel_row_weight hL)
    hp hpower hC hM (gWith_splitBinaryOrders_le hvz)
    (by
      have h := later_split_binary_gap hr hz
      rw [← Nat.cast_add,hm] at h
      push_cast at h ⊢
      nlinarith only [h,later_higman_gap_le_cubic z])

/-- Small-center nonsplit kernels can also use the later power bound only for the quotient. -/
theorem scaled_gWith_smallCenterKernelOrders_le_of_later_power {M C m r c z v L : ℕ}
    (hm : r+z=m) (hr : 55 ≤ r) (hz : 8*r ≤ z) (hc : 8*c ≤ r) (hv : 0 < v) (hvz : v ≤ 2^z)
    (hL : 256*L ≤ 2^m) (hp : FinitePointwise m) (hpower : PowerUpperBound M C)
    (hC : C ≤ 16) (hM : M ≤ z+1) :
    L*2^(2*m)*gWith (HasSmallCenterKernelOrders r c v) (2^r*v) ≤ g (2^m) :=
  scaled_le_of_binary_kernel_and_later_quotient_bound hr hm (by omega) hv hvz (later_kernel_row_weight hL)
    hp hpower hC hM (gWith_smallCenterKernelOrders_le hvz)
    (by
      have h := later_small_center_gap hr hz hc
      rw [← Nat.cast_add,hm] at h
      push_cast at h ⊢
      nlinarith only [h,later_higman_gap_le_cubic z])

end Erdos1160

/-- info: 'Erdos1160.scaled_gWith_smallCenterKernelOrders_le_of_later_power' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.scaled_gWith_smallCenterKernelOrders_le_of_later_power
