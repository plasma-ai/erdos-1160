module

public import Erdos1160.HigmanQuadraticConvolution
public import Erdos1160.HigmanQuadraticRank
public import Erdos1160.HigmanQuadraticRankLower

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The Gaussian bound for a quadratic displacement of rank `r`. -/
noncomputable def quadraticConvolutionBound (D r k : ℕ) : ℕ :=
  ∑ w : Fin (k + 1), gaussCard r w * gaussCard (D - r) (k - w)

/-- The largest Gaussian bound over the rank interval determined by the original fixed dimension. -/
noncomputable def quadraticConvolutionIntervalBound (d k f : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  let r := d - f
  let m := min f r
  (Finset.Icc (max 1 (f * r - m * (m + 1) / 2)) (D - f * (f + 1) / 2)).sup
    (fun rho => quadraticConvolutionBound D rho k)

/-- Eliminate the rank of the lifted displacement from the Gaussian convolution bound. -/
theorem card_invariantQuadraticKernel_le_convolution_interval (d k : ℕ)
    (A : AddAut (Fin d → ZMod 2)) (hA : A ≠ AddEquiv.refl _) :
    let f := Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
    Nat.card (InvariantQuadraticKernel d k A) ≤ quadraticConvolutionIntervalBound d k f := by
  let f := Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
  let r := d - f
  let m := min f r
  let D := d * (d + 1) / 2
  let rho := Module.finrank (ZMod 2) ((quadraticCoordinateEquiv A).toLinearMap - LinearMap.id).range
  have hlo : max 1 (f * r - m * (m + 1) / 2) ≤ rho :=
    max_le (quadratic_finrank_range_sub_id_pos A hA) (quadratic_rank_lower A)
  have hhi : rho ≤ D - f * (f + 1) / 2 := by
    have h := quadratic_rank_add_fixed_bound A
    change rho + f * (f + 1) / 2 ≤ D at h
    omega
  have hmem : rho ∈ Finset.Icc (max 1 (f * r - m * (m + 1) / 2)) (D - f * (f + 1) / 2) :=
    Finset.mem_Icc.mpr ⟨hlo, hhi⟩
  have h := card_invariantQuadraticKernel_le_gauss_sum d k A
  change Nat.card (InvariantQuadraticKernel d k A) ≤ quadraticConvolutionBound D rho k at h
  exact h.trans (Finset.le_sup (f := fun x => quadraticConvolutionBound D x k) hmem)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_invariantQuadraticKernel_le_convolution_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_invariantQuadraticKernel_le_convolution_interval
