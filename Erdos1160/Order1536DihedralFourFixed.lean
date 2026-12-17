module

public import Erdos1160.Order1536ComparisonSplit
public import Erdos1160.Order1536DihedralSmallRanks
public import Erdos1160.Order1536DihedralFixedFourRankAtLeastSix
public import Erdos1160.Order1536RankFourFourFixedInverters
public import Erdos1160.Order1536RankFiveFourFixedDihedral
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RestrictedKernelCount

@[expose] public section

open Finset

namespace Erdos1160

/-- All dihedral order-1536 groups with four rotation-fixed elements are
covered by the checked low, middle, and high kernel ranks. -/
theorem order1536_dihedral_four_fixed_le_of_kernel_bounds (A₃ A₄ : ℕ)
    (h₃ : gWith (fun N => Group.rank N = 3) 256 ≤ A₃)
    (h₄ : gWith (fun N => Group.rank N = 4) 256 ≤ A₄) :
    gWith (HasDihedralKernel256RotationFixed 4) 1536 ≤
      6468894577664 + 4096 * A₃ + 7680 * A₄ := by
  let Q : Fin 4 → FiniteGrp.{0} → Prop := ![
    fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N ≤ 3 ∧
      HasExactFixedDihedralRotation N 4 E,
    fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 4 ∧
      HasExactFixedDihedralRotation N 4 E,
    fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 5 ∧
      HasExactFixedDihedralRotation N 4 E,
    fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ 6 ≤ Group.rank N ∧
      HasExactFixedDihedralRotation N 4 E]
  have h := Higman.gWith_le_sum_of_order_cover Q (n := 1536)
    (P := HasDihedralKernel256RotationFixed 4) (by
      rintro E _ ⟨N, hN, h⟩
      by_cases hlo : Group.rank N ≤ 3
      · exact ⟨0, N, hN, hlo, h⟩
      by_cases hfour : Group.rank N = 4
      · exact ⟨1, N, hN, hfour, h⟩
      by_cases hfive : Group.rank N = 5
      · exact ⟨2, N, hN, hfive, h⟩
      · exact ⟨3, N, hN, by omega, h⟩)
  have h₀ : gWith (Q 0) 1536 ≤ 9042919424 + A₃ * 4096 :=
    order1536_dihedral_small_ranks_exact_fixed_le A₃ 4 (by decide) h₃
  have h₁ : gWith (Q 1) 1536 ≤ A₄ * 7680 :=
    (gWith_by_restricted_kernel_le (fun N => Group.rank N = 4)
      (fun N E => HasExactFixedDihedralRotation N 4 E) 256 1536 7680
      (fun N N' E e h => hasExactFixedDihedralRotation_changeKernel N N' E e h)
      gWith_order1536_rank_four_four_fixed_kernel_le).trans (Nat.mul_le_mul_right _ h₄)
  have h₂ : gWith (Q 2) 1536 ≤ 914785136640 :=
    gWith_order1536_rank_five_four_fixed_dihedral_le
  have h₃' : gWith (Q 3) 1536 ≤ 5545066521600 :=
    gWith_order1536_dihedral_four_fixed_rank_at_least_six_le
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two] at h
  exact (h.trans (Nat.add_le_add h₀ (Nat.add_le_add h₁ (Nat.add_le_add h₂ h₃')))).trans_eq (by omega)

/-- The certified small-kernel allowances suffice for the entire branch
with four rotation-fixed elements. -/
theorem order1536_dihedral_four_fixed_le
    (h₃ : gWith (fun N => Group.rank N = 3) 256 ≤ 7327744)
    (h₄ : gWith (fun N => Group.rank N = 4) 256 ≤ 433061888) :
    gWith (HasDihedralKernel256RotationFixed 4) 1536 ≤ 9824824316928 := by
  exact (order1536_dihedral_four_fixed_le_of_kernel_bounds _ _ h₃ h₄).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order1536_dihedral_four_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_dihedral_four_fixed_le
