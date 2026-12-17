module

public import Erdos1160.Order1536SymmetricComparison
public import Erdos1160.OrderFiveHundredTwelveRankTwo
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order1536NormalThreeWeighted

/-!
# Separate weights for the remaining Sylow-two kernel ranks

A group of rank d has at most 2^d binary characters. The bound on its
order-three actions is two at ranks two and three, and five at ranks
four and five.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- Order-512 kernels of the indicated rank with noncentral Frattini subgroup. -/
def NoncentralFrattiniRank (d : ℕ) (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = d ∧ ¬ frattini P ≤ center P

private theorem order512_noncentral_rank_eq_zero (d : ℕ) (hd : d < 2 ∨ 7 < d) :
    gWith (NoncentralFrattiniRank d) 512 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (Higman.gWith_le_of_order_cover (Q := fun _ => False) ?_).trans ?_
  · rintro P hP ⟨hr, hn⟩
    have h := order512_noncentral_frattini_middle_rank P hP hn
    omega
  · simp [gWith]

private theorem order512_noncentral_rank_weighted_sum_le_of_specific_ranks
    (B₂ B₃ B₄ B₅ : ℕ) (h₂ : gWith (NoncentralFrattiniRank 2) 512 ≤ B₂)
    (h₃ : gWith (NoncentralFrattiniRank 3) 512 ≤ B₃)
    (h₄ : gWith (NoncentralFrattiniRank 4) 512 ≤ B₄)
    (h₅ : gWith (NoncentralFrattiniRank 5) 512 ≤ B₅) :
    ∑ d : Fin 10, 2 ^ d.val * gWith (NoncentralFrattiniRank d.val) 512 ≤
      4 * B₂ + 8 * B₃ + 16 * B₄ + 32 * B₅ + 48692312670208 := by
  let A : Fin 10 → ℕ := ![0, 0, B₂, B₃, B₄, B₅, 692097908736, 2 ^ 35, 0, 0]
  have h (d : Fin 10) : gWith (NoncentralFrattiniRank d.val) 512 ≤ A d := by
    fin_cases d
    · exact (order512_noncentral_rank_eq_zero 0 (by decide)).le
    · exact (order512_noncentral_rank_eq_zero 1 (by decide)).le
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact order512_rank_six_noncentral_frattini_classes_le
    · exact order512_rank_seven_noncentral_frattini_classes_le
    · exact (order512_noncentral_rank_eq_zero 8 (by decide)).le
    · exact (order512_noncentral_rank_eq_zero 9 (by decide)).le
  calc
    _ ≤ ∑ d : Fin 10, 2 ^ d.val * A d :=
      sum_le_sum fun d _ => Nat.mul_le_mul_left _ (h d)
    _ = _ := by
      dsimp [A]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Fin.val_zero, Fin.val_succ, add_zero, mul_zero, zero_add]
      omega

private theorem order1536_normal_three_le_of_specific_kernel_bounds
    (B₂ B₃ B₄ B₅ : ℕ) (h₂ : gWith (NoncentralFrattiniRank 2) 512 ≤ B₂)
    (h₃ : gWith (NoncentralFrattiniRank 3) 512 ≤ B₃)
    (h₄ : gWith (NoncentralFrattiniRank 4) 512 ≤ B₄)
    (h₅ : gWith (NoncentralFrattiniRank 5) 512 ≤ B₅) :
    gWith HasNormalThree 1536 ≤ 62334988063057 + 4 * B₂ + 8 * B₃ + 16 * B₄ + 32 * B₅ := by
  refine (normal_three_two_power_classes_le_sum_rank 9).trans ?_
  calc
    _ ≤ ∑ d : Fin 10, (2 ^ d.val *
      gWith (fun P => Group.rank P = d.val ∧ frattini P ≤ center P) 512 +
        2 ^ d.val * gWith (NoncentralFrattiniRank d.val) 512) :=
      sum_le_sum fun d _ => by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (order512_rank_classes_le_central_add_noncentral d)
    _ ≤ 13642675392849 + (4 * B₂ + 8 * B₃ + 16 * B₄ + 32 * B₅ + 48692312670208) := by
      rw [sum_add_distrib]
      exact Nat.add_le_add order512_central_frattini_rank_weighted_sum_le
        (order512_noncentral_rank_weighted_sum_le_of_specific_ranks _ _ _ _ h₂ h₃ h₄ h₅)
    _ = _ := by omega

private theorem order1536_normal_two_noncentral_rank_le (d B : ℕ)
    (hB : gWith (NoncentralFrattiniRank d) 512 ≤ B) :
    gWith (HasNormalSylowTwoKernel (NoncentralFrattiniRank d)) 1536 ≤ frattiniThreeWeight d * B := by
  have h := normal_sylow_two_kernel_classes_le_of_frattini (NoncentralFrattiniRank d) 9
    (frattiniThreeWeight d) (fun P _ hP => by
      rw [hP.1, Higman.factorization_glCard_three]
      rfl)
  exact h.trans (Nat.mul_le_mul_left _ hB)

private theorem order1536_normal_two_low_le_of_specific_kernel_bounds
    (B₂ B₃ B₄ B₅ : ℕ) (h₂ : gWith (NoncentralFrattiniRank 2) 512 ≤ B₂)
    (h₃ : gWith (NoncentralFrattiniRank 3) 512 ≤ B₃)
    (h₄ : gWith (NoncentralFrattiniRank 4) 512 ≤ B₄)
    (h₅ : gWith (NoncentralFrattiniRank 5) 512 ≤ B₅) :
    gWith (HasNormalSylowTwoKernel RankFiveOrLowerNoncentralFrattini) 1536 ≤
      2 * B₂ + 2 * B₃ + 5 * B₄ + 5 * B₅ := by
  let F (i : Fin 4) := HasNormalSylowTwoKernel (NoncentralFrattiniRank (i.val + 2))
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1536)
    (P := HasNormalSylowTwoKernel RankFiveOrLowerNoncentralFrattini) (by
      rintro G _ ⟨P, hnormal, hlo, hhi, hn⟩
      change 2 ≤ Group.rank P at hlo
      change Group.rank P ≤ 5 at hhi
      let i : Fin 4 := ⟨Group.rank P - 2, by omega⟩
      exact ⟨i, P, hnormal, (Nat.sub_add_cancel hlo).symm, hn⟩)
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two] at h
  have h₂' : gWith (F 0) 1536 ≤ 2 * B₂ := by
    change gWith (HasNormalSylowTwoKernel (NoncentralFrattiniRank 2)) 1536 ≤ _
    simpa only [show frattiniThreeWeight 2 = 2 by decide +kernel] using
      order1536_normal_two_noncentral_rank_le 2 _ h₂
  have h₃' : gWith (F 1) 1536 ≤ 2 * B₃ := by
    change gWith (HasNormalSylowTwoKernel (NoncentralFrattiniRank 3)) 1536 ≤ _
    simpa only [show frattiniThreeWeight 3 = 2 by decide +kernel] using
      order1536_normal_two_noncentral_rank_le 3 _ h₃
  have h₄' : gWith (F 2) 1536 ≤ 5 * B₄ := by
    change gWith (HasNormalSylowTwoKernel (NoncentralFrattiniRank 4)) 1536 ≤ _
    simpa only [show frattiniThreeWeight 4 = 5 by decide +kernel] using
      order1536_normal_two_noncentral_rank_le 4 _ h₄
  have h₅' : gWith (F 3) 1536 ≤ 5 * B₅ := by
    change gWith (HasNormalSylowTwoKernel (NoncentralFrattiniRank 5)) 1536 ≤ _
    simpa only [show frattiniThreeWeight 5 = 5 by decide +kernel] using
      order1536_normal_two_noncentral_rank_le 5 _ h₅
  exact h.trans ((Nat.add_le_add h₂' (Nat.add_le_add h₃' (Nat.add_le_add h₄' h₅'))).trans_eq (by omega))

/-- The rank-two, symmetric quotient, and high-rank bounds leave
separate allowances for ranks three, four and five and for dihedral quotients. -/
theorem order1536_le_of_rank_three_four_five_and_dihedral_bounds
    (B₃ B₄ B₅ D : ℕ) (h₃ : gWith (NoncentralFrattiniRank 3) 512 ≤ B₃)
    (h₄ : gWith (NoncentralFrattiniRank 4) 512 ≤ B₄)
    (h₅ : gWith (NoncentralFrattiniRank 5) 512 ≤ B₅)
    (hD : gWith (HasDihedralKernel256RotationFixed 1) 1536 +
      gWith (HasDihedralKernel256RotationFixed 4) 1536 +
      gWith (HasDihedralKernel256RotationFixed 16) 1536 ≤ D) :
    g 1536 ≤ 94535968062436 + 10 * B₃ + 21 * B₄ + 37 * B₅ + D := by
  have h₂ : gWith (NoncentralFrattiniRank 2) 512 ≤ 15120465920 := by
    refine le_trans (Higman.gWith_le_of_order_cover ?_) order512_rank_two_classes_le
    intro P _ hP
    exact hP.1
  have hthree := order1536_normal_three_le_of_specific_kernel_bounds _ _ _ _ h₂ h₃ h₄ h₅
  have htwo := order1536_normal_two_low_le_of_specific_kernel_bounds _ _ _ _ h₂ h₃ h₄ h₅
  have hother := order1536_nonnormal_two_le_mixed_sum.trans
    (Nat.add_le_add (Nat.add_le_add hthree gWith_order1536_symmetric_four_le_sharp) hD)
  exact (order1536_le_of_low_rank_and_nonnormal_bounds _ _ htwo hother).trans_eq (by omega)

end Erdos1160

/-- info: 'Erdos1160.order1536_le_of_rank_three_four_five_and_dihedral_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_le_of_rank_three_four_five_and_dihedral_bounds
