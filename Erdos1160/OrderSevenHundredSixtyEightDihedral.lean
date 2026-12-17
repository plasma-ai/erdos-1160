module

public import Erdos1160.DihedralBoundedFixedRotationCount
public import Erdos1160.FrattiniImageSylowThree
public import Erdos1160.HigmanThirdLayerRankOneUnion
public import Erdos1160.OrderOneHundredTwentyEightFrattiniInverters
public import Erdos1160.OrderThreeHundredEightyFourRankBudget
import Erdos1160.OrderOneHundredTwentyEightRankFiveCount
import Erdos1160.OrderOneHundredTwentyEightVerifiedCertificates
import all Erdos1160.OrderThreeHundredEightyFourBudget
public import Erdos1160.RestrictedKernelCount

/-!
# The dihedral quotient family at order 768

The classes are counted over the eight possible generator ranks of their
order-128 kernels. Each rotation has at most eight fixed points.
-/

@[expose] public section

namespace Erdos1160

private def order128RotationCap (r : ℕ) : ℕ :=
  (3 ^ (r / 2 + (r / 2).factorial.factorization 3) - 1) / 2

private theorem gWith_bounded_dihedral_order128_kernel_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 128) :
    gWith (HasAtMostFixedDihedralRotation N 8) 768 ≤
      order128RotationCap (Group.rank N) * order128JointInverterCap (Group.rank N) / 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 7 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  have hP : (Nat.card P - 1) / 2 ≤ order128RotationCap (Group.rank N) := by
    have hcard := Nat.le_of_dvd (by positivity) hdiv
    unfold order128RotationCap
    omega
  have h := three_mul_gWith_atMostFixed_dihedral_rotation_le N hN' (by decide : 8 < 2 ^ 7) P hP
    (fun a ha hF => card_order128_joint_inverters_le hN a ha hF)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  rw [hN] at h
  simpa only [Nat.mul_comm _ 3] using h

/-- At most 2,484,546,560 classes of order 768 have a dihedral quotient whose
rotation fixes at most eight points of its order-128 kernel. -/
theorem gWith_order_seven_hundred_sixty_eight_dihedral_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 128 ∧
      HasAtMostFixedDihedralRotation N 8 E) 768 ≤ 2484546560 := by
  let P (N E : FiniteGrp.{0}) := HasAtMostFixedDihedralRotation N 8 E
  let Q (r : Fin 8) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 128 ∧ Group.rank N = r.val ∧ P N E
  let weight (r : Fin 8) := order128RotationCap r.val * order128JointInverterCap r.val / 3
  let caps : Fin 8 → ℕ := ![0, 1, 2816, 46864, 68096, 45854, 256, 1]
  have hQ (r : Fin 8) : gWith (Q r) 768 ≤ orderOneHundredTwentyEightRankCount r.val * weight r := by
    apply gWith_by_restricted_kernel_le (fun N => Group.rank N = r.val) P 128 768 (weight r)
    · exact fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h
    · intro N hN hr
      unfold weight
      rw [← hr]
      exact gWith_bounded_dihedral_order128_kernel_le N hN
  have hR (r : Fin 8) : orderOneHundredTwentyEightRankCount r.val ≤ caps r := by
    obtain ⟨h2, h3, h4⟩ := g_one_hundred_twenty_eight_middle_rank_caps
    fin_cases r
    · exact order_one_hundred_twenty_eight_rank_zero_eq_zero.le
    · exact order_one_hundred_twenty_eight_rank_one_le_one
    · exact h2
    · exact h3
    · exact h4
    · exact g_one_hundred_twenty_eight_rank_five_le
    · exact g_one_hundred_twenty_eight_rank_six_le
    · exact g_one_hundred_twenty_eight_rank_seven_le_one
  calc
    _ ≤ ∑ r, gWith (Q r) 768 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hP⟩
      have hRank := (card_frattini_of_two_pow_card (n := 7) hN).1
      exact ⟨⟨Group.rank N, by omega⟩, N, hN, rfl, hP⟩
    _ ≤ ∑ r, caps r * weight r := Finset.sum_le_sum fun r _ =>
      (hQ r).trans (Nat.mul_le_mul_right _ (hR r))
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_order_seven_hundred_sixty_eight_dihedral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order_seven_hundred_sixty_eight_dihedral_le
