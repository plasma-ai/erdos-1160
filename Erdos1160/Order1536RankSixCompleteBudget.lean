module

public import Erdos1160.Order1536RankSixMixedAbelianDoubleAction
public import Erdos1160.Order1536RankSixResidualBudget
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

namespace Erdos1160

private theorem order1536_rank_six_residual_count :
    gWith (HasNormalSylowTwoKernel RankSixResidualFrattini) 1536 ≤ 24601572671488 :=
  normal_sylow_two_order1536_rank_six_residual_le_mixed_frattini.trans
    normal_sylow_two_order1536_rank_six_mixed_abelian_noncentral_frattini_le

/-- The full rank-six family with noncentral Frattini subgroup and normal
Sylow two subgroup at order 1536 has a fixed absolute bound. -/
theorem order1536_normal_sylow_two_rank_six_noncentral_le :
    gWith (HasNormalSylowTwoKernel RankSixNoncentralFrattini) 1536 ≤ 25320530903040 :=
  normal_sylow_two_order1536_rank_six_le_of_residual_frattini.trans
    (Nat.add_le_add_left order1536_rank_six_residual_count _)

/-- Only the ranks at most five with noncentral Frattini subgroup remain in
the order-1536 normal Sylow two count. -/
theorem order1536_normal_sylow_two_le_of_low_rank_bound (B : ℕ)
    (hB : gWith (HasNormalSylowTwoKernel RankFiveOrLowerNoncentralFrattini) 1536 ≤ B) :
    gWith HasNormalSylowTwo 1536 ≤ 31418516597395 + B :=
  order1536_normal_sylow_two_le_of_two_residual_bounds 24601572671488 B
    order1536_rank_six_residual_count hB

/-- The full order-1536 bound reduces to the rank-two through rank-five
noncentral family and the groups with no normal Sylow two subgroup. -/
theorem order1536_le_of_low_rank_and_nonnormal_bounds (B C : ℕ)
    (hB : gWith (HasNormalSylowTwoKernel RankFiveOrLowerNoncentralFrattini) 1536 ≤ B)
    (hC : gWith (fun G => ¬ HasNormalSylowTwo G) 1536 ≤ C) :
    g 1536 ≤ 31418516597395 + B + C := by
  classical
  let F (i : Fin 2) (G : FiniteGrp.{0}) :=
    if i = 0 then HasNormalSylowTwo G else ¬ HasNormalSylowTwo G
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1536) (P := fun _ => True) (by
    intro G _ _
    by_cases hG : HasNormalSylowTwo G
    · exact ⟨0, by simpa [F] using hG⟩
    · exact ⟨1, by simpa [F] using hG⟩)
  have hg : gWith (fun _ => True) 1536 = g 1536 := by simp [gWith, g]
  rw [hg, Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add (order1536_normal_sylow_two_le_of_low_rank_bound B hB) hC)

end Erdos1160

/-- info: 'Erdos1160.order1536_normal_sylow_two_rank_six_noncentral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_normal_sylow_two_rank_six_noncentral_le

/-- info: 'Erdos1160.order1536_normal_sylow_two_le_of_low_rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_normal_sylow_two_le_of_low_rank_bound

/-- info: 'Erdos1160.order1536_le_of_low_rank_and_nonnormal_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_le_of_low_rank_and_nonnormal_bounds
