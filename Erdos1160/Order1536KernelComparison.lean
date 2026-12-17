module

public import Erdos1160.Order1536ComparisonSplit
public import Erdos1160.Order1536NormalThreeWeighted
public import Erdos1160.Order512RankSixNoncentralBudget
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# A common kernel allowance in the order-1536 comparison

The low-rank order-512 count contributes to both normal Sylow families.
A single bound on those kernels supplies both inputs.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The low-rank kernel allowance is the sum of the four rank strata. -/
theorem order512_low_noncentral_frattini_le_sum (B : Fin 4 → ℕ)
    (hB : ∀ d : Fin 4, gWith (fun P =>
      Group.rank P = d.val + 2 ∧ ¬ frattini P ≤ Subgroup.center P) 512 ≤ B d) :
    gWith RankFiveOrLowerNoncentralFrattini 512 ≤ ∑ d : Fin 4, B d := by
  let F (d : Fin 4) (P : FiniteGrp.{0}) :=
    Group.rank P = d.val + 2 ∧ ¬ frattini P ≤ Subgroup.center P
  have h := Higman.gWith_le_sum_of_order_cover F (n := 512)
    (P := RankFiveOrLowerNoncentralFrattini) (by
      rintro P _ ⟨h₂, h₅, hn⟩
      let i : Fin 4 := ⟨Group.rank P - 2, by omega⟩
      exact ⟨i, (Nat.sub_add_cancel h₂).symm, hn⟩)
  exact h.trans (Finset.sum_le_sum fun d _ => hB d)

/-- The Frattini automorphism bound gives at most five order-three action
classes for each kernel of rank at most five. -/
theorem order1536_normal_two_low_rank_le_of_kernel_bound (A : ℕ)
    (hA : gWith RankFiveOrLowerNoncentralFrattini 512 ≤ A) :
    gWith (HasNormalSylowTwoKernel RankFiveOrLowerNoncentralFrattini) 1536 ≤ 5 * A := by
  have h := normal_sylow_two_kernel_classes_le_of_frattini RankFiveOrLowerNoncentralFrattini 9 5
    (fun P _ hP => by
      have hr := hP.2.1
      generalize Group.rank P = d at hr ⊢
      rw [Higman.factorization_glCard_three]
      interval_cases d <;> decide +kernel)
  exact h.trans (Nat.mul_le_mul_left 5 hA)

/-- The order-1536 comparison has a fixed contribution and one shared
low-rank kernel allowance. -/
theorem order1536_le_add_low_kernel_and_mixed_quotient_bounds (A S D : ℕ)
    (hA : gWith RankFiveOrLowerNoncentralFrattini 512 ≤ A)
    (hS : gWith HasSymmetricFourKernelSixtyFour 1536 ≤ S)
    (hD : gWith (HasDihedralKernel256RotationFixed 1) 1536 +
      gWith (HasDihedralKernel256RotationFixed 4) 1536 +
      gWith (HasDihedralKernel256RotationFixed 16) 1536 ≤ D) :
    g 1536 ≤ 93753504660452 + 37 * A + S + D := by
  have hthree := order1536_normal_three_le_of_noncentral_kernel_bounds
    A 692097908736 hA order512_rank_six_noncentral_frattini_classes_le
  have htwo := order1536_normal_two_low_rank_le_of_kernel_bound A hA
  have hother := order1536_nonnormal_two_le_mixed_sum.trans
    (Nat.add_le_add (Nat.add_le_add hthree hS) hD)
  exact (order1536_le_of_low_rank_and_nonnormal_bounds _ _ htwo hother).trans_eq (by omega)

/-- One low-rank kernel bound and two mixed quotient bounds suffice for
the order-1536 comparison. -/
theorem order1536_le_two_pow49_of_low_kernel_and_mixed_quotient_bounds
    (hA : gWith RankFiveOrLowerNoncentralFrattini 512 ≤ 2 ^ 43)
    (hS : gWith HasSymmetricFourKernelSixtyFour 1536 ≤ 2 ^ 44)
    (hD : gWith (HasDihedralKernel256RotationFixed 1) 1536 +
      gWith (HasDihedralKernel256RotationFixed 4) 1536 +
      gWith (HasDihedralKernel256RotationFixed 16) 1536 ≤ 2 ^ 46) :
    g 1536 ≤ 2 ^ 49 :=
  (order1536_le_add_low_kernel_and_mixed_quotient_bounds _ _ _ hA hS hD).trans
    (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order1536_le_two_pow49_of_low_kernel_and_mixed_quotient_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_le_two_pow49_of_low_kernel_and_mixed_quotient_bounds
