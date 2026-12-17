module

public import Erdos1160.Order1536SpecificRankComparison
import all Erdos1160.Order1536SpecificRankComparison
public import Erdos1160.Order1536FixedFreeDihedralBound
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

namespace Erdos1160

/-- Only kernel ranks three through five and rotation fixed subgroup orders
four and sixteen remain in the order-1536 comparison. -/
theorem order1536_le_of_specific_kernel_and_fixed_rotation_bounds
    (B₃ B₄ B₅ D : ℕ) (h₃ : gWith (NoncentralFrattiniRank 3) 512 ≤ B₃)
    (h₄ : gWith (NoncentralFrattiniRank 4) 512 ≤ B₄)
    (h₅ : gWith (NoncentralFrattiniRank 5) 512 ≤ B₅)
    (hD : gWith (HasDihedralKernel256RotationFixed 4) 1536 +
      gWith (HasDihedralKernel256RotationFixed 16) 1536 ≤ D) :
    g 1536 ≤ 82579510413554 + 10 * B₃ + 21 * B₄ + 37 * B₅ + D := by
  classical
  have h₂ : gWith (NoncentralFrattiniRank 2) 512 ≤ 15120465920 := by
    refine le_trans (Higman.gWith_le_of_order_cover ?_) order512_rank_two_classes_le
    intro P _ hP
    exact hP.1
  have hmixed : gWith (HasNormalSylowTwoKernel RankSixResidualFrattini) 1536 ≤ 2748779069440 :=
    normal_sylow_two_order1536_rank_six_residual_le_mixed_frattini.trans
      normal_sylow_two_order1536_rank_six_mixed_abelian_noncentral_frattini_tight_le
  have hlow := order1536_normal_two_low_le_of_specific_kernel_bounds _ _ _ _ h₂ h₃ h₄ h₅
  have htwo := order1536_normal_sylow_two_le_of_two_residual_bounds _ _ hmixed hlow
  have hthree := order1536_normal_three_le_of_specific_kernel_bounds _ _ _ _ h₂ h₃ h₄ h₅
  have h₁ : gWith (HasDihedralKernel256RotationFixed 1) 1536 ≤ 9896335953166 :=
    gWith_order1536_fixed_free_dihedral_le
  have hdihedral : gWith (HasDihedralKernel256RotationFixed 1) 1536 +
      gWith (HasDihedralKernel256RotationFixed 4) 1536 +
      gWith (HasDihedralKernel256RotationFixed 16) 1536 ≤ 9896335953166 + D := by
    rw [Nat.add_assoc]
    exact Nat.add_le_add h₁ hD
  have hother := order1536_nonnormal_two_le_mixed_sum.trans
    (Nat.add_le_add (Nat.add_le_add hthree gWith_order1536_symmetric_four_le_sharp) hdihedral)
  let F (i : Fin 2) (G : FiniteGrp.{0}) :=
    if i = 0 then HasNormalSylowTwo G else ¬ HasNormalSylowTwo G
  have hg := Higman.gWith_le_sum_of_order_cover F (n := 1536) (P := fun _ => True) (by
    intro G _ _
    by_cases hG : HasNormalSylowTwo G
    · exact ⟨0, by simpa [F] using hG⟩
    · exact ⟨1, by simpa [F] using hG⟩)
  have hg' : gWith (fun _ => True) 1536 = g 1536 := by simp [gWith, g]
  rw [hg', Fin.sum_univ_two] at hg
  exact (hg.trans (Nat.add_le_add htwo hother)).trans_eq (by omega)

end Erdos1160

/-- info: 'Erdos1160.order1536_le_of_specific_kernel_and_fixed_rotation_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_le_of_specific_kernel_and_fixed_rotation_bounds
