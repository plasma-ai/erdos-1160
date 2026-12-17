module

public import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
public import Erdos1160.TwoGroupTable
import all Erdos1160.FiniteNoncentralThirdLayerTwo

/-!
# Finite counts for a third layer of order four with scalar rank at least four

The Jacobi chart gives a count at each generating rank. Sum over the admissible
ranks to obtain a finite exponent bound.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

/-- The normalized chart exponent at an admissible generator rank. -/
def centralThirdLayerFourRankFourProfileExponent (n d : ℕ) : ℕ :=
  let k := n - d - 2
  if 4 ≤ d ∧ d + 6 ≤ n then
    (k + 2) * (d * (d + 1) / 2) + d * k + 2 * k - (d.choose 3 - (d - 4).choose 3)
  else 0

/-- The largest chart exponent over the generator ranks. -/
noncomputable def centralThirdLayerFourRankFourFiniteMaximum (n : ℕ) : ℕ :=
  (range (n + 1)).sup (centralThirdLayerFourRankFourProfileExponent n)

/-- The finite chart exponent with both rank sums included. -/
noncomputable def centralThirdLayerFourRankFourFiniteExponent (n : ℕ) : ℕ :=
  centralThirdLayerFourRankFourFiniteMaximum n + Nat.clog 2 ((n + 1) ^ 2)

/-- The normalized chart bounds the actual classes with scalar rank at least four. -/
theorem gWith_centralThirdLayerFourScalarRankFour_le_finite (n : ℕ) :
    gWith (HasCentralThirdLayerFourScalarRankAtLeast 4) (2 ^ n) ≤
      2 ^ centralThirdLayerFourRankFourFiniteExponent n := by
  let M := centralThirdLayerFourRankFourFiniteMaximum n
  have hsum : gWith (HasCentralThirdLayerFourScalarRankAtLeast 4) (2 ^ n) ≤ (n + 1) ^ 2 * 2 ^ M := by
    refine gWith_rank_slices_le _ (fun d => 4 ≤ d ∧ d + 6 ≤ n) ?_ ?_
    · intro G hG hP
      have h := rank_bounds_of_centralThirdLayerFourScalarRankAtLeast hG hP
      exact ⟨by omega, h⟩
    · intro d hd h
      let k := n - d - 2
      have harg : (2 + k) + d = n := by dsimp [k]; omega
      have hc := gWith_centralThirdLayerFourScalarRankAtLeast_le d k 4
      rw [harg] at hc
      refine hc.trans (Nat.mul_le_mul (Nat.succ_le_succ hd) (Nat.pow_le_pow_right (by decide) ?_))
      simpa only [centralThirdLayerFourRankFourProfileExponent, ite_eq_left h, k, M,
        centralThirdLayerFourRankFourFiniteMaximum] using
        (Finset.le_sup (f := centralThirdLayerFourRankFourProfileExponent n)
          (mem_range.mpr (Nat.lt_succ_of_le hd)))
  calc
    _ ≤ (n + 1) ^ 2 * 2 ^ M := hsum
    _ ≤ 2 ^ Nat.clog 2 ((n + 1) ^ 2) * 2 ^ M :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, add_comm]; rfl

end Erdos1160.Higman
