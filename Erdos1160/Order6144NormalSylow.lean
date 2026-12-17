module

public import Erdos1160.CentralFrattiniRankCount
public import Erdos1160.NormalSylowTwoClassTwoRankBudget
public import Erdos1160.NormalThreeRankCount
import Erdos1160.Order1024LowRankCount
import Erdos1160.Order1024RankFourBarCount
import Erdos1160.PositiveRelationDrop
import Erdos1160.RankKernelSingleStepCount
import Erdos1160.ScalarRootRankDescendants

/-!
# The order-6144 normal Sylow count with a covered Sylow two-subgroup
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- The Sylow two-subgroup has central Frattini subgroup or a rank outside
ranks five through eight. -/
def Order2048CoveredNormalKernel (P : FiniteGrp.{0}) : Prop :=
  (Group.rank P ≤ 4 ∨ 9 ≤ Group.rank P) ∨ frattini P ≤ center P

private def order2048CoveredRankCap (d : ℕ) : ℕ :=
  if 5 ≤ d ∧ d ≤ 8 then centralFrattiniRankBound 11 d
  else if d = 2 then 113975547133952 * 2 ^ 19
  else if d = 3 then 22467180083806208 * 2 ^ 27
  else if d = 4 then 71603384066506752 * 2 ^ 30
  else if d = 11 then 1
  else (d / 2 + 1) * 2 ^ d * 2 ^ ((10 - d) * ((d + 1).choose 2 + d) + d * (10 - d).choose 2)

private theorem order2048_covered_rank_le (d : ℕ) (hd : d ≤ 11) :
    gWith (fun P => Order2048CoveredNormalKernel P ∧ Group.rank P = d) 2048 ≤
      order2048CoveredRankCap d := by
  by_cases hm : 5 ≤ d ∧ d ≤ 8
  · rw [order2048CoveredRankCap, ite_eq_left hm]
    exact (Higman.gWith_le_of_order_cover (fun P _ ⟨h, hr⟩ =>
      ⟨hr, h.resolve_left (by rw [hr]; omega)⟩)).trans (central_frattini_rank_classes_le 11 d hd)
  have hsub : gWith (fun P => Order2048CoveredNormalKernel P ∧ Group.rank P = d) 2048 ≤
      gWith (fun P => Group.rank P = d) 2048 :=
    Higman.gWith_le_of_order_cover (fun _ _ h => h.2)
  apply hsub.trans
  by_cases h₂ : d = 2
  · subst d
    rw [order2048CoveredRankCap, ite_eq_right (by decide : ¬ (5 ≤ 2 ∧ 2 ≤ 8)), ite_eq_left rfl]
    exact (rank_two_group_classes_le_quotient_classes_mul 2 8 1).trans
      (Nat.mul_le_mul_right _ order1024_rank_two_classes_le)
  by_cases h₃ : d = 3
  · subst d
    rw [order2048CoveredRankCap, ite_eq_right (by decide : ¬ (5 ≤ 3 ∧ 3 ≤ 8)),
      ite_eq_right (by decide : 3 ≠ 2), ite_eq_left rfl]
    exact (rank_two_group_classes_le_quotient_classes_mul 3 7 1).trans
      (Nat.mul_le_mul_right _ order1024_rank_three_le)
  by_cases h₄ : d = 4
  · subst d
    rw [order2048CoveredRankCap, ite_eq_right (by decide : ¬ (5 ≤ 4 ∧ 4 ≤ 8)),
      ite_eq_right (by decide : 4 ≠ 2), ite_eq_right (by decide : 4 ≠ 3), ite_eq_left rfl]
    exact (rank_two_group_classes_le_positive_quotient_mul 4 5 1).trans
      (Nat.mul_le_mul_right _ order1024_rank_four_le_71603384066506752)
  by_cases h₁₁ : d = 11
  · subst d
    rw [order2048CoveredRankCap, ite_eq_right (by decide : ¬ (5 ≤ 11 ∧ 11 ≤ 8)),
      ite_eq_right (by decide : 11 ≠ 2), ite_eq_right (by decide : 11 ≠ 3),
      ite_eq_right (by decide : 11 ≠ 4), ite_eq_left rfl]
    exact rank_two_group_classes_singleStep_le 11 0
  rw [order2048CoveredRankCap, ite_eq_right hm, ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄, ite_eq_right h₁₁]
  have h := rank_two_group_classes_scalarRoot_le d (10 - d)
  rw [show d + 1 + (10 - d) = 11 by omega] at h
  exact h

/-- Both normal Sylow families with a covered Sylow two-subgroup contribute
at most 1.65 × 10²⁷ classes of order 6144. -/
theorem gWith_order6144_normal_sylow_covered_le :
    gWith (fun G => HasNormalThreeWithComplement Order2048CoveredNormalKernel G ∨
      HasNormalSylowTwoKernel Order2048CoveredNormalKernel G) 6144 ≤ 1650000000000000000000000000 := by
  classical
  let P := HasNormalThreeWithComplement Order2048CoveredNormalKernel
  let Q := HasNormalSylowTwoKernel Order2048CoveredNormalKernel
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![P, Q]
  have hcover : gWith (fun G => P G ∨ Q G) 6144 ≤ gWith P 6144 + gWith Q 6144 := by
    have h := Higman.gWith_le_sum_of_order_cover F (n := 6144)
      (P := fun G => P G ∨ Q G) (by
        rintro _ _ (h | h)
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩)
    simpa only [F, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hP : gWith P 6144 ≤ ∑ d ∈ range 12, 2 ^ d * order2048CoveredRankCap d := by
    apply (normal_three_two_power_classes_le_sum_rank_of_complements 11 Order2048CoveredNormalKernel).trans
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_le_sum
    intro d _
    rw [show (fun P : FiniteGrp.{0} => Group.rank P = d.val ∧ Order2048CoveredNormalKernel P) =
        (fun P => Order2048CoveredNormalKernel P ∧ Group.rank P = d.val) from
      funext fun _ => propext and_comm]
    exact Nat.mul_le_mul_left _ (order2048_covered_rank_le _ (by omega))
  have hQ : gWith Q 6144 ≤ ∑ d ∈ range 12, frattiniThreeWeight d * order2048CoveredRankCap d :=
    normal_sylow_two_kernel_le_rank_sum Order2048CoveredNormalKernel 11 order2048CoveredRankCap
      order2048_covered_rank_le
  exact hcover.trans ((Nat.add_le_add hP hQ).trans (by decide +kernel))

end Erdos1160

/--
info: 'Erdos1160.gWith_order6144_normal_sylow_covered_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order6144_normal_sylow_covered_le
