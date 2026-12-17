module

public import Erdos1160.HighSocleExcessTail
import Erdos1160.ChiefFactorLogBound
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! # The size of a terminal group affordable in the regular action -/

@[expose] public section

namespace Erdos1160

private theorem polynomial_le_binary_power {r : ℕ} (hr : 80 ≤ r) : 1024 * r ^ 5 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    have hd : (r + 1) ^ 5 ≤ 2 * r ^ 5 := by
      apply Nat.le_of_mul_le_mul_left (c := 8 ^ 5) _ (by decide)
      calc
        _ = (8 * (r + 1)) ^ 5 := (mul_pow _ _ _).symm
        _ ≤ (9 * r) ^ 5 := Nat.pow_le_pow_left (by omega) _
        _ = 9 ^ 5 * r ^ 5 := mul_pow _ _ _
        _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
    rw [pow_succ]
    calc
      _ ≤ 1024 * (2 * r ^ 5) := Nat.mul_le_mul_left _ hd
      _ = (1024 * r ^ 5) * 2 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right 2 ih

private theorem four_pow_le_factorial {d : ℕ} (hd : 9 ≤ d) : 4 ^ d ≤ d.factorial := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    rw [pow_succ, Nat.factorial_succ, Nat.mul_comm (d + 1)]
    exact Nat.mul_le_mul ih (by omega)

/-- At sufficiently large orders the complete chief-factor envelope already fits below 2^d. -/
theorem chiefFactorEnvelope_le_two_pow_card {d : ℕ} (hd : 0 < d) (hl : 80 ≤ d.log2) :
    chiefFactorEnvelope d ≤ 2 ^ d := by
  let l := d.log2
  let a := d.factorization 2
  let q := oddPart d
  have hx : 2 ^ a * q < 2 ^ (l + 1) := (two_pow_mul_oddPart d).trans_lt Nat.lt_log2_self
  have hq := odd_oddPart hd.ne'
  have ha : a ≤ l := by
    exact (Nat.le_log2 hd.ne').mpr (Nat.ordProj_le 2 hd.ne')
  have haR : (a : ℝ) ≤ l := by exact_mod_cast ha
  have hlR : 1 ≤ (l : ℝ) := by exact_mod_cast (show 1 ≤ l from (by decide : 1 ≤ 80).trans hl)
  have ha0 : 0 ≤ (a : ℝ) := by positivity
  have hlog := chiefFactorEnvelope_log_le_of_lt_two_pow hq hx
  rw [two_pow_mul_oddPart] at hlog
  have hnat : 3 * (l + 1) ^ 3 ≤ d := by
    have hp : (l + 1) ^ 3 ≤ (2 * l) ^ 3 := Nat.pow_le_pow_left (by omega) _
    have h35 : l ^ 3 ≤ l ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    calc
      _ ≤ 3 * (2 * l) ^ 3 := Nat.mul_le_mul_left _ hp
      _ = 24 * l ^ 3 := by ring
      _ ≤ 1024 * l ^ 5 := Nat.mul_le_mul (by decide) h35
      _ ≤ 2 ^ l := polynomial_le_binary_power hl
      _ ≤ _ := Nat.log2_self_le hd.ne'
  have hm := show (3 : ℝ) * ((l : ℝ) + 1) ^ 3 ≤ d by exact_mod_cast hnat
  have hma : (a : ℝ) ^ 3 ≤ ((l : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ ha0 (by linarith only [haR]) 3
  have hmb : ((l : ℝ) + 1 - a) ^ 3 ≤ ((l : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ (by linarith only [haR]) (by linarith only [ha0]) 3
  have hcross := mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ l + 1 by linarith only [haR])
    (show (0 : ℝ) ≤ l + 1 by positivity)
  have h23 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ l + 1 by linarith only [hlR])
    (sq_nonneg ((l : ℝ) + 1))
  have henv : Real.logb 2 (chiefFactorEnvelope d) ≤ d := by
    push_cast at hlog
    nlinarith only [hlog, hma, hmb, hcross, h23, hm, sq_nonneg ((l : ℝ) + 1)]
  have hreal := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < chiefFactorEnvelope d by exact_mod_cast chiefFactorEnvelope_pos hd)).mp henv
  rw [Real.rpow_natCast] at hreal
  exact_mod_cast hreal

/-- The full regular census forces the terminal order itself below the allowance once its
binary logarithm reaches 80. -/
theorem card_le_bits_of_affordable_regular_terminal {b : ℕ} (D : FiniteGrp.{0})
    (hD : HasAffordableTerminalOrder b D) (hl : 80 ≤ (Nat.card D).log2) : Nat.card D ≤ b := by
  let d := Nat.card D
  have hd : 0 < d := Nat.card_pos
  have hbig : 9 ≤ d := by
    calc
      _ ≤ 2 ^ 80 := by decide
      _ ≤ 2 ^ d.log2 := Nat.pow_le_pow_right (by decide) hl
      _ ≤ d := Nat.log2_self_le hd.ne'
  have hlen : 0 < d.primeFactorsList.length := by
    by_contra! hz
    have hnil : d.primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
    have hp := Nat.prod_primeFactorsList hd.ne'
    rw [hnil, List.prod_nil] at hp
    omega
  have hp : 2 ^ (d + d) ≤ 2 ^ (b + d) := by
    calc
      _ = 4 ^ d := by rw [← two_mul, pow_mul]; norm_num
      _ ≤ d.factorial := four_pow_le_factorial hbig
      _ ≤ d.factorial ^ d.primeFactorsList.length :=
        (pow_one d.factorial).symm.le.trans (Nat.pow_le_pow_right (Nat.factorial_pos _) hlen)
      _ ≤ 2 ^ b * chiefFactorEnvelope d := hD
      _ ≤ 2 ^ b * 2 ^ d := Nat.mul_le_mul_left _ (chiefFactorEnvelope_le_two_pow_card hd hl)
      _ = _ := (pow_add _ _ _).symm
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  omega

/-- On a tall binary row the terminal allowance fits below the available core exponent. -/
theorem terminal_bits_le_two_pow_core_headroom {a m s : ℕ}
    (hs : s ≤ m - (a + 1)) (ht : 165 ≤ m - (a + 1)) (htall : 16 * (m - (a + 1)) ≤ a) :
    max (2 ^ 80) (highSocleExcessBits a m) ≤ 2 ^ (highSocleCoreCutoff a m - (2 * s + 1)) := by
  let t := m - (a + 1)
  let U := highSocleCoreCutoff a m
  let r := U - (2 * s + 1)
  have ht' : 165 ≤ t := ht
  have hs' : s ≤ t := hs
  have ha : 16 * t ≤ a := htall
  have hsqrt : Nat.sqrt (a * t) ≤ U := (le_max_right _ _).trans (le_max_left _ _)
  have h4 : 4 * t ≤ U := by
    refine (Nat.le_sqrt'.mpr ?_).trans hsqrt
    calc
      (4 * t) ^ 2 = (16 * t) * t := by ring
      _ ≤ a * t := Nat.mul_le_mul_right _ ha
  have htr : t ≤ r := by dsimp only [r]; omega
  have hUr : U + 1 ≤ 3 * r := by dsimp only [r]; omega
  have hr : 80 ≤ r := by omega
  have har : a ≤ 9 * r ^ 2 := by
    calc
      _ ≤ a * t := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (Nat.sqrt (a * t) + 1) ^ 2 := (Nat.lt_succ_sqrt' _).le
      _ ≤ (3 * r) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have hdiff : 2 * a - 5 * t ≤ 18 * r ^ 2 := by omega
  have hb : highSocleExcessBits a m ≤ 1024 * r ^ 5 := by
    calc
      _ ≤ 60 * t ^ 3 + (2 * a - 5 * t) ^ 2 * t := Nat.div_le_self _ _
      _ ≤ 60 * r ^ 3 + (18 * r ^ 2) ^ 2 * r :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left htr 3))
          (Nat.mul_le_mul (Nat.pow_le_pow_left hdiff 2) htr)
      _ = 60 * r ^ 3 + 324 * r ^ 5 := by ring
      _ ≤ _ := by
        have := Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 3 ≤ 5)
        omega
  exact max_le (Nat.pow_le_pow_right (by decide) hr) (hb.trans (polynomial_le_binary_power hr))

end Erdos1160
