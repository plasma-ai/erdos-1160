module

public import Erdos1160.ClassTwoKernelRankCount

@[expose] public section

namespace Erdos1160.Higman

/-- Evaluate the Gaussian convolution across every admissible displacement
rank before taking the minimum with the spectral fixed-kernel bound. -/
def classTwoKernelConvolutionBound (d k : ℕ) : ℕ :=
  let D := d * (d + 1) / 2
  (gaussProduct D k + ∑ f : Fin d,
    let r := d - f.val
    let m := min f.val r
    let lo := max 1 (f.val * r - m * (m + 1) / 2)
    let hi := D - f.val * (f.val + 1) / 2
    let conv := (Finset.Icc lo hi).sup fun ρ => ∑ w : Fin (k + 1),
      gaussProduct ρ w * gaussProduct (D - ρ) (k - w)
    let spec := 2 ^ (k * (d * (max f.val (r / 2) + 1) / 2))
    let count := min (glCard d) (gaussProduct d f * (2 ^ (f.val * r) * glCard r))
    count * min (gaussProduct D k) (min conv spec)) / glCard d

/-- Count central elementary-square groups using both fixed-kernel bounds. -/
theorem central_elementary_square_count_rank_le_convolution (d k : ℕ) :
    gWith (fun G => HasCentralElementarySquares G ∧ Group.rank G = d) (2 ^ (d + k)) ≤
      classTwoKernelConvolutionBound d k := by
  simpa only [classTwoKernelConvolutionBound, quadraticKernelSumBound,
    quadraticNonidentityKernelBound, quadraticConvolutionIntervalBound, quadraticConvolutionBound,
    gaussProduct_eq_gaussCard] using central_elementary_square_count_rank_le_split_bound d k

end Erdos1160.Higman
