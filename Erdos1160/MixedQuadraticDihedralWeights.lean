module

public import Erdos1160.BinaryInvolutionSum
/-!
# Rank-profile weights for mixed dihedral groups with central elementary squares
-/

@[expose] public section

open Finset

namespace Erdos1160

open Higman

/-- The coefficient-space dimension bound for a rotation of moving dimension `2 * k`. -/
def mixedQuadraticDihedralSpectralCap (d k : ℕ) : ℕ :=
  let c := d * (max (d - 2 * k) k + 1) / 2
  if 7 ≤ d then min c ((d + 1).choose 2 - (2 * d - 2)) else c

/-- The smaller of the joint inverter bound and the fixed-square bound. -/
def mixedQuadraticDihedralFibreWeight (n d k : ℕ) : ℕ :=
  let f := d - 2 * k
  let z := n - d
  min (binaryInvolutionSum f * gaussProduct (2 * k) k * 2 ^ (z * max (f + 1) k + f))
    (4 * (d + 1) * 2 ^ ((n + d) ^ 2 / 8 + n))

/-- The bound on the contribution of a single rank and moving dimension. -/
def mixedQuadraticDihedralWeight (n d k : ℕ) : ℕ :=
  2 ^ ((n - d) * mixedQuadraticDihedralSpectralCap d k) *
    mixedQuadraticDihedralFibreWeight n d k

/-- The sum of the bounds over the possible ranks and positive half moving dimensions. -/
def mixedQuadraticDihedralProfileSum (n : ℕ) : ℕ :=
  ∑ d ∈ Icc 2 n, ∑ k ∈ Icc 1 (d / 2), mixedQuadraticDihedralWeight n d k

end Erdos1160
