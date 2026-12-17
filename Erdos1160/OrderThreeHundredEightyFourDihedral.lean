module

public import Erdos1160.DihedralBoundedFixedRotationCount
public import Erdos1160.FrattiniImageSylowThree
public import Erdos1160.HigmanThirdLayerRankOneUnion
public import Erdos1160.OrderOneHundredNinetyTwoRankBudget
public import Erdos1160.OrderSixtyFourFrattiniInverters
public import Erdos1160.OrderSixtyFourLowRank
import Erdos1160.OrderSixtyFourRankFiveCount
public import Erdos1160.RestrictedKernelCount

/-!
# The dihedral quotient family at order 384

The classes are counted over the seven possible generator ranks of their
order-64 kernels. Each rotation has at most four fixed points.
-/

@[expose] public section

namespace Erdos1160

private def orderSixtyFourRotationCap (r : ℕ) : ℕ :=
  (3 ^ (r / 2 + (r / 2).factorial.factorization 3) - 1) / 2

private theorem gWith_bounded_dihedral_order_sixty_four_kernel_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 64) :
    gWith (HasAtMostFixedDihedralRotation N 4) 384 ≤
      orderSixtyFourRotationCap (Group.rank N) * (orderSixtyFourInverterCap (Group.rank N) * 4) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 6 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  have hP : (Nat.card P - 1) / 2 ≤ orderSixtyFourRotationCap (Group.rank N) := by
    have hcard := Nat.le_of_dvd (by positivity) hdiv
    unfold orderSixtyFourRotationCap
    omega
  have h := gWith_atMostFixed_dihedral_rotation_le N hN' (by decide : 4 < 2 ^ 6) P hP
    (fun a ha hF => card_order_sixty_four_inverters_le hN a ha hF)
  rwa [hN] at h

/-- At most 1,479,264 classes of order 384 have a dihedral quotient whose
rotation fixes at most four points of its order-64 kernel. -/
theorem gWith_order_three_hundred_eighty_four_dihedral_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧
      HasAtMostFixedDihedralRotation N 4 E) 384 ≤ 1479264 := by
  let P (N E : FiniteGrp.{0}) := HasAtMostFixedDihedralRotation N 4 E
  let Q (r : Fin 7) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 64 ∧ Group.rank N = r.val ∧ P N E
  let weight (r : Fin 7) := orderSixtyFourRotationCap r.val * (orderSixtyFourInverterCap r.val * 4)
  let caps : Fin 7 → ℕ := ![0, 1, 205, 717, 137, 7, 1]
  have hQ (r : Fin 7) : gWith (Q r) 384 ≤ orderSixtyFourRankCount r.val * weight r := by
    apply gWith_by_restricted_kernel_le (fun N => Group.rank N = r.val) P 64 384 (weight r)
    · exact fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h
    · intro N hN hr
      unfold weight
      rw [← hr]
      exact gWith_bounded_dihedral_order_sixty_four_kernel_le N hN
  have hR (r : Fin 7) : orderSixtyFourRankCount r.val ≤ caps r := by
    obtain ⟨h2, h3, h4⟩ := order_sixty_four_middle_rank_caps
    fin_cases r
    · exact order_sixty_four_rank_zero_eq_zero.le
    · exact order_sixty_four_rank_one_le_one
    · exact h2
    · exact h3
    · exact h4
    · exact g_sixty_four_rank_five_le_seven
    · exact order_sixty_four_rank_six_le_one
  calc
    _ ≤ ∑ r, gWith (Q r) 384 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hP⟩
      have hRank := (card_frattini_of_order_sixty_four hN).1
      exact ⟨⟨Group.rank N, by omega⟩, N, hN, rfl, hP⟩
    _ ≤ ∑ r, caps r * weight r := Finset.sum_le_sum fun r _ =>
      (hQ r).trans (Nat.mul_le_mul_right _ (hR r))
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_order_three_hundred_eighty_four_dihedral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order_three_hundred_eighty_four_dihedral_le
