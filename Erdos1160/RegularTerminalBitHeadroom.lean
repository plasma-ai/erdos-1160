module

public import Erdos1160.TallRegularTerminalSize
import all Erdos1160.TallRegularTerminalSize

/-! # Regular terminal orders on the remaining high rows -/

@[expose] public section

namespace Erdos1160

private theorem affordable_regular_order_le_at_middle_height {b : ℕ} (D : FiniteGrp.{0})
    (hD : HasAffordableTerminalOrder b D) (h55 : 55 ≤ (Nat.card D).log2)
    (h80 : (Nat.card D).log2 < 80) : Nat.card D ≤ b := by
  let d := Nat.card D
  let a := d.factorization 2
  change d.log2 < 80 at h80
  have hpos : 0 < d := Nat.card_pos
  have hlarge : 2 ^ 55 ≤ d :=
    ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h55)).trans (Nat.log2_self_le hpos.ne')
  have hd : d < 2 ^ 80 := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide)
    (show d.log2 + 1 ≤ 80 by omega))
  have ha : a ≤ 80 := ((Nat.le_log2 hpos.ne').mpr (Nat.ordProj_le 2 hpos.ne')).trans h80.le
  have haR : (a : ℝ) ≤ 80 := by exact_mod_cast ha
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have hlog := chiefFactorEnvelope_log_le_of_lt_two_pow (odd_oddPart hpos.ne')
    ((two_pow_mul_oddPart d).trans_lt hd)
  rw [two_pow_mul_oddPart] at hlog
  have henv : Real.logb 2 (chiefFactorEnvelope d) ≤ d := by
    have hl : (2 : ℝ) ^ 55 ≤ d := by exact_mod_cast hlarge
    have hc := pow_le_pow_left₀ ha0 haR 3
    have hdif := pow_le_pow_left₀ (show (0 : ℝ) ≤ 80 - a by linarith only [haR])
      (show 80 - (a : ℝ) ≤ 80 by linarith only [ha0]) 3
    change Real.logb 2 (chiefFactorEnvelope d) ≤ (a : ℝ) ^ 3 / 6 + (80 - (a : ℝ)) ^ 3 / 15 +
      4 / 3 * 80 ^ 2 + 2 / 3 * a * 80 at hlog
    linarith only [hlog, hl, hc, hdif, haR]
  have hr := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < chiefFactorEnvelope d by exact_mod_cast chiefFactorEnvelope_pos hpos)).mp henv
  rw [Real.rpow_natCast] at hr
  have hE : chiefFactorEnvelope d ≤ 2 ^ d := by exact_mod_cast hr
  have h9 : 9 ≤ d := (by decide : 9 ≤ 2 ^ 55).trans hlarge
  have hlen : 1 ≤ d.primeFactorsList.length := by
    by_contra! hz
    have hnil : d.primeFactorsList = [] := List.length_eq_zero_iff.mp (by omega)
    have hp := Nat.prod_primeFactorsList hpos.ne'
    rw [hnil, List.prod_nil] at hp
    omega
  have he : 2 ^ (d + d) ≤ 2 ^ (b + d) := by
    calc
      _ = 4 ^ d := by rw [← two_mul, pow_mul]; norm_num
      _ ≤ d.factorial := four_pow_le_factorial h9
      _ ≤ d.factorial ^ d.primeFactorsList.length :=
        (pow_one d.factorial).symm.le.trans (Nat.pow_le_pow_right (Nat.factorial_pos _) hlen)
      _ ≤ 2 ^ b * chiefFactorEnvelope d := hD
      _ ≤ 2 ^ b * 2 ^ d := Nat.mul_le_mul_left _ hE
      _ = _ := (pow_add _ _ _).symm
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  omega

/-- Below the tall-row range the complete regular census forces its terminal below
two to the power of one third of the remaining height. -/
theorem card_affordable_terminal_le_two_pow_third {a m : ℕ} (D : FiniteGrp.{0})
    (hD : HasAffordableTerminalOrder (highSocleExcessBits a m) D)
    (ht : 165 ≤ m - (a + 1)) (hshort : a ≤ 16 * (m - (a + 1))) :
    Nat.card D ≤ 2 ^ ((m - (a + 1)) / 3) := by
  let t := m - (a + 1)
  let r := t / 3
  let d := Nat.card D
  have ht' : 165 ≤ t := ht
  have ha : a ≤ 16 * t := hshort
  have hr : 55 ≤ r := by dsimp [r]; omega
  have h4 : t ≤ 4 * r := by dsimp [r]; omega
  have hp : 1024 * r ^ 5 ≤ 2 ^ r := by
    by_cases h80 : 80 ≤ r
    · exact polynomial_le_binary_power h80
    · calc
        _ ≤ 1024 * 80 ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ ≤ 2 ^ 55 := by decide
        _ ≤ _ := Nat.pow_le_pow_right (by decide) hr
  have hb : highSocleExcessBits a m ≤ 7 * t ^ 3 := by
    apply (Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 180)).mpr
    have hdiff : 2 * a - 5 * t ≤ 32 * t := by omega
    have hterm := Nat.mul_le_mul_right t (Nat.pow_le_pow_left hdiff 2)
    change 60 * t ^ 3 + (2 * a - 5 * t) ^ 2 * t ≤ _
    nlinarith only [hterm, Nat.zero_le (t ^ 3)]
  have hb2 : highSocleExcessBits a m ≤ 2 ^ r := by
    refine hb.trans (le_trans ?_ hp)
    have h35 := Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 3 ≤ 5)
    calc
      _ ≤ 7 * (4 * r) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 3)
      _ = 448 * r ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul (by decide) h35
  by_cases h80 : 80 ≤ d.log2
  · exact (card_le_bits_of_affordable_regular_terminal D hD h80).trans hb2
  by_cases h55 : 55 ≤ d.log2
  · exact (affordable_regular_order_le_at_middle_height D hD h55 (lt_of_not_ge h80)).trans hb2
  · exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega : d.log2 + 1 ≤ r))

end Erdos1160
