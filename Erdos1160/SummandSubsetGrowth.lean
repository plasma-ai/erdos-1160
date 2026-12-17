module

public import Erdos1160.SizedModuleSummandCensus
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Erdos1160

private theorem subsetCount_weighted (q N d : ℕ) (hq : 0 < q) :
    summandSubsetCount N d * q^N ≤ q^d * (q+1)^N := by
  induction N generalizing d with
  | zero =>
    have h : summandSubsetCount 0 d ≤ 1 := by simpa using summandSubsetCount_le_pow 0 d
    simpa using h.trans (Nat.one_le_pow d q hq)
  | succ N ih =>
    cases d with
    | zero =>
      simpa [summandSubsetCount] using Nat.pow_le_pow_left (Nat.le_succ q) (N+1)
    | succ d =>
      rw [summandSubsetCount_succ_succ]
      calc
        _ = (summandSubsetCount N (d+1)*q^N + summandSubsetCount N d*q^N)*q := by rw [pow_succ q]; ring
        _ ≤ (q^(d+1)*(q+1)^N + q^d*(q+1)^N)*q := Nat.mul_le_mul_right _ (Nat.add_le_add (ih _) (ih _))
        _ = q^(d+1)*(q+1)^(N+1) := by rw [pow_succ, pow_succ (q+1)]; ring

/-- The summand count for ambient dimension at most `q*d` grows at most as `(3*q)^d`. -/
theorem summandSubsetCount_mul_le (q d : ℕ) (hq : 0 < q) :
    summandSubsetCount (q*d) d ≤ (3*q)^d := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hbase : ((q : ℝ)+1)^q ≤ 3*(q : ℝ)^q := calc
    _ = ((1+(q : ℝ)⁻¹)*(q : ℝ))^q := by congr 1; field_simp
    _ = (1+(q : ℝ)⁻¹)^q * (q : ℝ)^q := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le) (by positivity)
  have hnat : (q+1)^q ≤ 3*q^q := by exact_mod_cast hbase
  refine Nat.le_of_mul_le_mul_right (c := q^(q*d)) ?_ (Nat.pow_pos hq)
  calc
    _ ≤ q^d*(q+1)^(q*d) := subsetCount_weighted q (q*d) d hq
    _ = q^d*((q+1)^q)^d := by rw [pow_mul]
    _ ≤ q^d*(3*q^q)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnat d)
    _ = (3*q)^d*q^(q*d) := by rw [mul_pow, mul_pow, pow_mul]; ring

end Erdos1160
