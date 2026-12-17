module

public import Erdos1160.Order1536ComparisonSplit
public import Erdos1160.Order1536DihedralSmallRanks
public import Erdos1160.Order1536SixteenFixedRankSix
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Finset

namespace Erdos1160

/-- At sixteen rotation-fixed elements, ranks at most three and ranks at
least six have an explicit combined allowance. -/
theorem order1536_dihedral_sixteen_fixed_le_of_middle_rank_bounds (C₄ C₅ : ℕ)
    (h₃ : gWith (fun N => Group.rank N = 3) 256 ≤ 7327744)
    (h₄ : gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 4 ∧
      HasExactFixedDihedralRotation N 16 E) 1536 ≤ C₄)
    (h₅ : gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 5 ∧
      HasExactFixedDihedralRotation N 16 E) 1536 ≤ C₅) :
    gWith (HasDihedralKernel256RotationFixed 16) 1536 ≤ 44544850560000 + C₄ + C₅ := by
  let Q : Fin 4 → FiniteGrp.{0} → Prop := ![
    fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N ≤ 3 ∧
      HasExactFixedDihedralRotation N 16 E,
    fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 4 ∧
      HasExactFixedDihedralRotation N 16 E,
    fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 5 ∧
      HasExactFixedDihedralRotation N 16 E,
    fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ 6 ≤ Group.rank N ∧
      HasExactFixedDihedralRotation N 16 E]
  have h := Higman.gWith_le_sum_of_order_cover Q (n := 1536)
    (P := HasDihedralKernel256RotationFixed 16) (by
      rintro E _ ⟨N, hN, h⟩
      by_cases hlo : Group.rank N ≤ 3
      · exact ⟨0, N, hN, hlo, h⟩
      by_cases hfour : Group.rank N = 4
      · exact ⟨1, N, hN, hfour, h⟩
      by_cases hfive : Group.rank N = 5
      · exact ⟨2, N, hN, hfive, h⟩
      · exact ⟨3, N, hN, by omega, h⟩)
  have h₀ : gWith (Q 0) 1536 ≤ 516402708480 :=
    order1536_dihedral_small_ranks_exact_fixed_le 7327744 16 (by decide) h₃
  have h₃' : gWith (Q 3) 1536 ≤ 44028447851520 :=
    gWith_order1536_sixteen_fixed_rank_at_least_six_le
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two] at h
  exact (h.trans (Nat.add_le_add h₀ (Nat.add_le_add h₄ (Nat.add_le_add h₅ h₃')))).trans_eq (by omega)

end Erdos1160

/-- info: 'Erdos1160.order1536_dihedral_sixteen_fixed_le_of_middle_rank_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_dihedral_sixteen_fixed_le_of_middle_rank_bounds
