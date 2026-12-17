module

public import Erdos1160.Order1536DihedralRankFiveFixedFourCount
public import Erdos1160.Order1536RankFiveQuaternionObstruction
public import Erdos1160.Order256RankFiveNoncentralElementaryFrattini

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RestrictedKernelCount

/-!
# All rank-five kernels with four rotation-fixed elements

The quaternion Frattini model is impossible. Elementary Frattini kernels
are covered by the central square count and the common-line chart count.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

private theorem gWith_order1536_rank_five_four_fixed_noncentral_elementary_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
      RankFiveNoncentralElementaryFrattini N ∧ HasExactFixedDihedralRotation N 4 E) 1536 ≤
      32212254720 := by
  have h := gWith_by_restricted_kernel_le RankFiveNoncentralElementaryFrattini
    (fun N => HasExactFixedDihedralRotation N 4) 256 1536 61440
    (fun N N' E e h => hasExactFixedDihedralRotation_changeKernel N N' E e h)
    (fun N hN hR => gWith_rank_five_four_fixed_dihedral_kernel_le N hN hR.1)
  exact h.trans (Nat.mul_le_mul_right _ order256_rank_five_noncentral_elementary_frattini_le)

/-- Every order-1536 dihedral extension with four rotation-fixed elements
and an order-256 rank-five kernel falls in the stated numerical bound. -/
theorem gWith_order1536_rank_five_four_fixed_dihedral_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
      Group.rank N = 5 ∧ HasExactFixedDihedralRotation N 4 E) 1536 ≤ 914785136640 := by
  let C (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
    (Higman.HasCentralElementarySquares N ∧ Group.rank N = 5) ∧ HasExactFixedDihedralRotation N 4 E
  let M (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
    RankFiveNoncentralElementaryFrattini N ∧ HasExactFixedDihedralRotation N 4 E
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![C, M]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1536) (P := fun E => ∃ N : FiniteGrp.{0},
    Nat.card N = 256 ∧ Group.rank N = 5 ∧ HasExactFixedDihedralRotation N 4 E) (by
      rintro E _ ⟨N, hN, hr, S, d, hf⟩
      obtain ⟨u⟩ := order256_rank_five_four_fixed_frattini_elementary hN hr d hf
      by_cases hcent : frattini N ≤ center N
      · have hp := IsPGroup.of_card (p := 2) (n := 8) hN
        have hle : closure (Set.range fun x : N => x ^ 2) ≤ frattini N := by
          apply (closure_le _).mpr
          rintro _ ⟨x, rfl⟩
          rw [← exponentTwoLayer_top_eq_frattini hp]
          exact square_mem_exponentTwoLayer (mem_top x)
        have hsq (z : frattini N) : z ^ 2 = 1 := by
          apply u.injective
          rw [map_pow, map_one]
          apply Multiplicative.toAdd.injective
          funext i
          change ((2 : ℕ) • (u z).toAdd i) = 0
          rw [two_nsmul]
          exact CharTwo.add_self_eq_zero _
        have hc : Higman.HasCentralElementarySquares N :=
          ⟨hle.trans hcent, fun x => Subtype.ext
            (congrArg (fun z : frattini N => (z : N)) (hsq ⟨x, hle x.property⟩))⟩
        exact ⟨0, N, hN, ⟨hc, hr⟩, S, d, hf⟩
      · exact ⟨1, N, hN, ⟨hr, ⟨u⟩, hcent⟩, S, d, hf⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add gWith_order1536_dihedral_rank_five_four_fixed_central_square_le
    gWith_order1536_rank_five_four_fixed_noncentral_elementary_le)

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_rank_five_four_fixed_dihedral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_rank_five_four_fixed_dihedral_le
