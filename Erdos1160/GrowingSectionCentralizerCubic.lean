module

public import Erdos1160.GrowingRadicalSocleCoverage
public import Erdos1160.SolvableChiefFactorCubicBound
import all Erdos1160.HighSocleExcessTail
import Erdos1160.NormalSylowTwoNilpotentComplementTail
import Mathlib.Tactic.Linarith

/-! # Centralizer counts with a growing window on simple socle orders -/

public section

namespace Erdos1160

private theorem growing_socle_chief_cost_le {w s : ℕ} (hpos : 0 < w) (hw : w ≤ 2^s)
    (hs : 12 ≤ s) :
    2^(2*(s^3/3))*(w*chiefFactorEnvelope w) ≤ 2^(s^3+2*s) := by
  let h := s^3/3+1
  have hround : (s : ℝ)^3 ≤ 3*(h : ℝ) := by
    exact_mod_cast (show s^3 ≤ 3*h by dsimp [h]; omega)
  have h12 : (12 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hE : chiefFactorEnvelope w ≤ 2^h := by
    have hposE : 0 < (chiefFactorEnvelope w : ℝ) := by exact_mod_cast chiefFactorEnvelope_pos hpos
    have hlog := chiefFactorEnvelope_log_le_of_order_le_two_pow hpos hw
    have hreal : (chiefFactorEnvelope w : ℝ) ≤ (2 : ℝ)^h := by
      rw [← Real.rpow_natCast,← Real.logb_le_iff_le_rpow (by norm_num) hposE]
      nlinarith only [hlog,hround,mul_nonneg (sq_nonneg (s : ℝ)) (sub_nonneg.mpr h12)]
    exact_mod_cast hreal
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hE)).trans
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right Nat.two_pos
  dsimp only [h]
  omega

/-- Any independent bound for the count of simple types at each realized order can be used. -/
theorem gWith_radicalSocleOrdersIn_le_binary_cubic {w s : ℕ} (P : ℕ → Prop)
    (hpos : 0 < w) (hw : w ≤ 2^s) (hs : 12 ≤ s) (hP : ∀ r, 0 < r → P r →
      gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) r ≤ r^(s^2/3)) :
    gWith (HasRadicalSocleOrdersIn P) w ≤ 2^(s^3+2*s) := by
  let T (r : ℕ) := gWith (fun S => IsSimpleGroup S ∧ ¬ IsMulCommutative S) r
  let b := 2*(s^3/3)
  let Q := HasLowCostSocleProfileWith T b
  have hcover : gWith (HasRadicalSocleOrdersIn P) w ≤ gWith (HasSolvableRadicalQuotientIn Q) w := by
    apply Higman.gWith_le_of_order_cover
    intro W hW h
    exact lowCostRadicalQuotient_of_growingSocleCensus (hW.trans_le hw) h hP
  have hcount := gWith_radical_quotient_le_with_terminal_excess Q
    (hasLowCostSocleProfileWith_mulEquiv_iff T b) b
    (fun d hd => gWith_low_cost_radical_free_le_with T (fun _ => le_rfl) b d hd) w hpos
  exact (hcover.trans hcount).trans (growing_socle_chief_cost_le hpos hw hs)

/-- The regular permutation representation pays the simple-type cost when three times
the order times its number of prime factors is at most the square of the size parameter. -/
theorem gWith_growingRegularSocle_le_binary_cubic {w s : ℕ} (hpos : 0 < w)
    (hw : w ≤ 2^s) (hs : 12 ≤ s) :
    gWith (HasRadicalSocleOrdersIn (fun r => 3*(r*r.primeFactorsList.length) ≤ s^2)) w ≤
      2^(s^3+2*s) := by
  apply gWith_radicalSocleOrdersIn_le_binary_cubic _ hpos hw hs
  intro r hr h
  calc
    _ ≤ r.factorial^r.primeFactorsList.length := gWith_le_regular_perm_tuples _ _
    _ ≤ (r^r)^r.primeFactorsList.length := Nat.pow_le_pow_left (Nat.factorial_le_pow _) _
    _ = r^(r*r.primeFactorsList.length) := (pow_mul _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right hr ((Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
      (by simpa only [Nat.mul_comm 3] using h))

/-- The section bound is allowed to vary with the ambient order. -/
theorem gWith_boundedSimpleSections_le_binary_cubic_of_quadratic_window {w s B : ℕ}
    (hpos : 0 < w) (hw : w ≤ 2^s) (hs : 12 ≤ s) (hB : 3*(B*B.log2) ≤ s^2) :
    gWith (fun W => HasBoundedSimpleSections B W) w ≤ 2^(s^3+2*s) := by
  apply (Higman.gWith_le_of_order_cover (Q := HasRadicalSocleOrdersIn
    (fun r => 3*(r*r.primeFactorsList.length) ≤ s^2)) ?_).trans
      (gWith_growingRegularSocle_le_binary_cubic hpos hw hs)
  intro W _ h
  apply hasRadicalSocleOrdersIn_of_bounded_sections h
  intro r hr hrB
  have hlog := (Nat.le_log2 (hr.trans_le hrB).ne').mpr
    ((two_pow_primeFactorsList_length_le hr.ne').trans hrB)
  exact (Nat.mul_le_mul_left 3 (Nat.mul_le_mul hrB hlog)).trans hB

end Erdos1160

/-- info: 'Erdos1160.gWith_boundedSimpleSections_le_binary_cubic_of_quadratic_window' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_boundedSimpleSections_le_binary_cubic_of_quadratic_window
