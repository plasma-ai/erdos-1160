module

public import Erdos1160.Hypotheses
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quadratic Higman differences for bounded binary kernels -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem quadratic_nonneg_from {A B C x z : ℝ}
    (hA : 0≤A) (hB : 0≤2*A*x+B) (hC : 0≤(A*x+B)*x+C) (hz : x≤z) :
    0≤(A*z+B)*z+C := by
  nlinarith only [mul_nonneg hA (sq_nonneg (z-x)),mul_nonneg hB (sub_nonneg.mpr hz),hC]

private theorem small_center_gap_rows : ∀ (i : Fin 55), (4 ≤ i.val) →
    let r : ℤ := i.val
    let c : ℤ := ((4*(i.val-1)-1)/9 : ℕ)
    let z : ℤ := 40430-r
    let A := 12*(r-1)-27*c
    let B := 12*(r-1)*(r-3)-54*r^2-27*c
    let C := 4*(r^3-1)-24*(r^2-1)+12*(r-1)-54*(26245+r)
    0≤A ∧ 0≤2*A*z+B ∧ 0≤(A*z+B)*z+C := by decide

private theorem split_gap_rows : ∀ (i : Fin 55), (2 ≤ i.val) →
    let r : ℤ := i.val
    let z : ℤ := 355-r
    let A := 12*(r-1)
    let B := 12*(r-1)*(r-3)-54*r^2+27
    let C := 4*(r^3-1)-24*(r^2-1)+12*(r-1)-54*26235-27*r
    0≤A ∧ 0≤2*A*z+B ∧ 0≤(A*z+B)*z+C := by decide

/-- The exact cubic difference pays all bounded kernel and center relators
at ambient exponent 40430, uniformly over the eligible center exponents. -/
theorem boundedSmallCenter_higman_gap {r c z : ℕ} (hr : 4≤r) (hr' : r≤54)
    (hc : 9*c<4*(r-1)) (hm : 40430≤r+z) :
    (26245:ℝ)+(r:ℝ)+((r^2*z+c*(z+1).choose 2:ℕ):ℝ) ≤
      higmanExponent (r+z)-higmanExponent (z+1) := by
  let k := (4*(r-1)-1)/9
  let A := 12*((r:ℝ)-1)-27*k
  let B := 12*((r:ℝ)-1)*(r-3)-54*(r:ℝ)^2-27*k
  let C := 4*((r:ℝ)^3-1)-24*((r:ℝ)^2-1)+12*((r:ℝ)-1)-54*(26245+(r:ℝ))
  let x := (40430:ℝ)-r
  obtain ⟨hA,hB,hC⟩ := small_center_gap_rows ⟨r,by omega⟩ hr
  have ha : 0≤A := by
    simpa only [A,k,Fin.val_mk,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,
      Int.cast_natCast,Int.cast_one,Int.cast_ofNat] using Int.cast_nonneg (R := ℝ) hA
  have hb : 0≤2*A*x+B := by
    simpa only [A,B,x,k,Fin.val_mk,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,
      Int.cast_natCast,Int.cast_one,Int.cast_ofNat] using Int.cast_nonneg (R := ℝ) hB
  have hc' : 0≤(A*x+B)*x+C := by
    simpa only [A,B,C,x,k,Fin.val_mk,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,
      Int.cast_natCast,Int.cast_one,Int.cast_ofNat] using Int.cast_nonneg (R := ℝ) hC
  have hz : x≤(z:ℝ) := by
    have h : (40430:ℝ)≤(r:ℝ)+z := by exact_mod_cast hm
    dsimp [x]; linarith only [h]
  have h := quadratic_nonneg_from ha hb hc' hz
  have hk : c≤k := by dsimp [k]; omega
  have hcost := Nat.mul_le_mul_right ((z+1).choose 2) hk
  have hcost' := (Nat.cast_le (α := ℝ)).mpr hcost
  dsimp only [A,B,C] at h
  unfold higmanExponent
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_choose_two,Nat.cast_one,Nat.cast_ofNat] at hcost' ⊢
  nlinarith only [h,hcost']

/-- Outside the central involution case, the exact split action cost is paid
at ambient exponent 355 for every binary kernel of order at most 2^54. -/
theorem boundedSplit_higman_gap {r z : ℕ} (hr : 2≤r) (hr' : r≤54) (hm : 355≤r+z) :
    (((r+z)/2:ℕ):ℝ)+(26235:ℝ)+(r:ℝ)^2*z+higmanExponent (z+1)-(z:ℝ) ≤
      higmanExponent (r+z) := by
  let A := 12*((r:ℝ)-1)
  let B := 12*((r:ℝ)-1)*(r-3)-54*(r:ℝ)^2+27
  let C := 4*((r:ℝ)^3-1)-24*((r:ℝ)^2-1)+12*((r:ℝ)-1)-54*26235-27*(r:ℝ)
  let x := (355:ℝ)-r
  obtain ⟨hA,hB,hC⟩ := split_gap_rows ⟨r,by omega⟩ hr
  have ha : 0≤A := by
    simpa only [A,Fin.val_mk,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,
      Int.cast_natCast,Int.cast_one,Int.cast_ofNat] using Int.cast_nonneg (R := ℝ) hA
  have hb : 0≤2*A*x+B := by
    simpa only [A,B,x,Fin.val_mk,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,
      Int.cast_natCast,Int.cast_one,Int.cast_ofNat] using Int.cast_nonneg (R := ℝ) hB
  have hc : 0≤(A*x+B)*x+C := by
    simpa only [A,B,C,x,Fin.val_mk,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,
      Int.cast_natCast,Int.cast_one,Int.cast_ofNat] using Int.cast_nonneg (R := ℝ) hC
  have hz : x≤(z:ℝ) := by
    have h : (355:ℝ)≤(r:ℝ)+z := by exact_mod_cast hm
    dsimp [x]; linarith only [h]
  have h := quadratic_nonneg_from ha hb hc hz
  have hdiv : (((r+z)/2:ℕ):ℝ)*2≤(r:ℝ)+z := by
    exact_mod_cast Nat.div_mul_le_self (r+z) 2
  dsimp only [A,B,C] at h
  unfold higmanExponent
  push_cast only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  nlinarith only [h,hdiv]

end Erdos1160
