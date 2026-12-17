module

public import Erdos1160.HigmanSimsFirstHeightUnion
import all Erdos1160.HigmanSimsFirstHeightBudget

/-! # Cubic reserves for flags and small cores below the critical binary rank -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem rank_gap_product {z d a b : ℝ} (ha : 0 ≤ a*z) (hb : 0 ≤ b*z)
    (hu : a*z ≤ 2*z-d) (hl : b*z ≤ 4*d+z) :
    a^2*b*z^3 ≤ (2*z-d)^2*(4*d+z) := by
  have hsq := mul_le_mul hu hu ha (ha.trans hu)
  nlinarith only [mul_le_mul hsq hl hb (mul_self_nonneg _)]

private theorem flag_mixed_square {z d s a : ℝ} (hz : 0 ≤ z) (hs : 0 ≤ s)
    (ha : 0 ≤ a*z) (hl : a*z ≤ d) :
    s*(z^2-d^2-s*z) ≤ (1-a^2)^2/4*z^3 := by
  have hsq := mul_le_mul hl hl ha (ha.trans hl)
  have hcoef := mul_le_mul_of_nonneg_left hsq hs
  nlinarith only [hcoef,mul_nonneg (sq_nonneg (s-(1-a^2)*z/2)) hz]

/-- The intrinsic flag saving pays the mixed rows and the quadratic overhead
up to five thirds of the rank complement. -/
theorem finite_flag_cubic_reserve {d z s m : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hsd : s ≤ d)
    (hz : 8192 ≤ z) (hm : d+z=m) (hlo : 3*d ≤ 5*z) :
    z*d^2/2+s*(z^2-d^2-s*z)/2+16*m^2 ≤ 2/27*m^3 := by
  have hz₀ : 0 ≤ z := by linarith only [hz]
  have hm₀ : 8192 ≤ m := by linarith only [hz,hm,hd]
  by_cases h : 5*d ≤ 2*z
  · have hdsq := mul_le_mul h h (by positivity) (by positivity)
    have hdz := mul_le_mul_of_nonneg_right h hz₀
    have hn : 0 ≤ z^2-d^2-z*(d+s) := by
      nlinarith only [hdsq,hdz,mul_le_mul_of_nonneg_left hsd hz₀,sq_nonneg z]
    have hcharge := mul_nonneg (sub_nonneg.mpr hsd) hn
    have hcube := mul_nonneg (sq_nonneg (z-3*d)) (show 0 ≤ m by linarith only [hm₀])
    have hlarge := mul_nonneg (sub_nonneg.mpr hm₀) (sq_nonneg m)
    rw [← hm] at hlarge hcube ⊢
    nlinarith only [hcharge,hlarge,hcube]
  · have hgap : 54*(s*(z^2-d^2-s*z)/2+z^3/72) ≤ (2*z-d)^2*(4*d+z) := by
      have hp (a b : ℝ) (ha : 0 ≤ a*z) (hb : 0 ≤ b*z) (hu : a*z ≤ 2*z-d)
          (hl : b*z ≤ 4*d+z) := rank_gap_product ha hb hu hl
      have hF (a : ℝ) (ha : 0 ≤ a*z) (hl : a*z ≤ d) := flag_mixed_square hz₀ hs ha hl
      have hz₃ := pow_nonneg hz₀ 3
      by_cases h₁ : 2*d ≤ z
      · nlinarith only [hp (3/2) (13/5) (by positivity) (by positivity) (by linarith only [h₁])
          (by linarith only [h]),hF (2/5) (by positivity) (by linarith only [h]),hz₃]
      by_cases h₂ : 4*d ≤ 3*z
      · nlinarith only [hp (5/4) 3 (by positivity) (by positivity) (by linarith only [h₂])
          (by linarith only [h₁]),hF (1/2) (by positivity) (by linarith only [h₁]),hz₃]
      by_cases h₃ : d ≤ z
      · nlinarith only [hp 1 4 (by positivity) (by positivity) (by linarith only [h₃])
          (by linarith only [h₂]),hF (3/4) (by positivity) (by linarith only [h₂]),hz₃]
      have hzero := hF 1 (by positivity) (by linarith only [h₃])
      by_cases h₄ : 2*d ≤ 3*z
      · nlinarith only [hp (1/2) 5 (by positivity) (by positivity) (by linarith only [h₄])
          (by linarith only [h₃]),hzero,hz₃]
      nlinarith only [hp (1/3) 7 (by positivity) (by positivity) (by linarith only [hlo])
        (by linarith only [h₄]),hzero,hz₃]
    have hm₂ := pow_le_pow_left₀ (show 0 ≤ m by linarith only [hm₀])
      (show m ≤ 8*z/3 by linarith only [hm,hlo]) 2
    rw [← hm] at hm₂ ⊢
    nlinarith only [hm₂,hgap,mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg z)]

private theorem finite_small_core_reserve {z d m : ℝ} (hz : 8192 ≤ z) (hd : 0 ≤ d)
    (hm : d+z=m) (hlo : 10*d ≤ 17*z) :
    z*d^2/2+d*z+z^3/100+z^2 ≤ 2/27*m^3-5/2*m^2 := by
  have hz₀ : 0 ≤ z := by linarith only [hz]
  have hgap : 69/100*z^3 ≤ (2*z-d)^2*(4*d+z) := by
    have hp (a b : ℝ) (ha : 0 ≤ a*z) (hb : 0 ≤ b*z) (hu : a*z ≤ 2*z-d)
        (hl : b*z ≤ 4*d+z) := rank_gap_product ha hb hu hl
    have hz₃ := pow_nonneg hz₀ 3
    by_cases h₁ : d ≤ z
    · nlinarith only [hp 1 1 (by positivity) (by positivity) (by linarith only [h₁])
        (by linarith only [hd]),hz₃]
    by_cases h₂ : 2*d ≤ 3*z
    · nlinarith only [hp (1/2) 5 (by positivity) (by positivity) (by linarith only [h₂])
        (by linarith only [h₁]),hz₃]
    by_cases h₃ : 3*d ≤ 5*z
    · nlinarith only [hp (1/3) 7 (by positivity) (by positivity) (by linarith only [h₃])
        (by linarith only [h₂]),hz₃]
    nlinarith only [hp (3/10) (23/3) (by positivity) (by positivity) (by linarith only [hlo])
      (by linarith only [h₃])]
  have hm₂ := pow_le_pow_left₀ (show 0 ≤ m by linarith only [hz₀,hd,hm])
    (show m ≤ 27*z/10 by linarith only [hm,hlo]) 2
  rw [← hm] at hm₂ ⊢
  nlinarith only [hm₂,hgap,mul_le_mul_of_nonneg_right hlo hz₀,
    mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg z),sq_nonneg z]

/-- A core of at most one fiftieth of the complement pays its full profile
count up to seventeen tenths of the complement. -/
theorem SimsOuterProfile.Witness.finite_small_core_exponent {m d c : ℕ} {P : SimsOuterProfile m d c}
    {G : Type} [Group G] [Finite G] (W : P.Witness G) (hc : 3 ≤ c) (hd : d ≤ m)
    (hz : 8192 ≤ m-d) (hlo : 10*d ≤ 17*(m-d)) (hsmall : 50*P.coreSize ≤ m-d) :
    (P.totalExponent : ℝ) ≤ (2/27:ℝ)*m^3-(5/2)*m^2 := by
  let z := m-d
  let K := P.layout.layerSize 2*P.tailHeight+P.higherPairs
  have h := W.totalExponent_add_firstExcess_le hc
  obtain ⟨hH,hK,_⟩ := height_pair_bounds (P := P) hc
  have hbase : P.totalExponent+P.firstExcess*d.choose 2 ≤ z*d.choose 2+d*z+P.coreSize*K+P.tailHeight^2 :=
    le_trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)) h
  have hmix := Nat.mul_le_mul hsmall hK
  have hraw : 100*P.totalExponent ≤ 100*z*d.choose 2+100*d*z+z^3+100*z^2 := by
    change 50*P.coreSize*(2*K) ≤ z*z^2 at hmix
    change P.tailHeight^2 ≤ z^2 at hH
    nlinarith only [hbase,hmix,hH,Nat.zero_le (P.firstExcess*d.choose 2)]
  have hR := (Nat.cast_le (α := ℝ)).mpr hraw
  push_cast only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_choose_two] at hR
  have hm : (d:ℝ)+z=m := by exact_mod_cast Nat.add_sub_of_le hd
  have hbudget := finite_small_core_reserve (by exact_mod_cast hz : (8192:ℝ) ≤ z)
    (Nat.cast_nonneg (α := ℝ) d) hm (by exact_mod_cast hlo)
  nlinarith only [hR,hbudget,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) z)]

end Erdos1160.Higman
