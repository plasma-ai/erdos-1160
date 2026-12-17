module

public import Erdos1160.NormalTwoRankCount
public import Erdos1160.OrderSevenHundredSixtyEight
public import Erdos1160.Order768MixedIndexFourThreeAction
import all Erdos1160.Order256RankBudget
import all Erdos1160.Order256RankFiveMixedAbelianFrattini
import all Erdos1160.Order768NormalSylowBudget
import Erdos1160.DihedralBinaryKernelCount

/-!
# A smaller normal Sylow-two count at order 768

The mixed rank-five kernels with a Frattini centralizer of index four
admit a smaller bound on their nontrivial action representatives.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private def reducedOrder768KernelFamily : Fin 10 → FiniteGrp.{0} → Prop :=
  Fin.lastCases RankFiveMixedAbelianFrattiniIndexFour
    (fun d P => Group.rank P = d.val ∧ ¬ RankFiveMixedAbelianFrattiniIndexFour P)

private def reducedOrder768KernelCap : Fin 10 → ℕ :=
  Fin.lastCases (2 ^ 28) (fun d => if d = 5 then 1229303933 else order256RankCap d)

private def reducedOrder768ActionCap : Fin 10 → ℕ :=
  Fin.lastCases 1 (fun d => order768ThreeActionCap d.val)

private theorem order256_rank_five_without_mixed_index_four_le :
    gWith (fun P => Group.rank P = 5 ∧ ¬ RankFiveMixedAbelianFrattiniIndexFour P) 256 ≤
      1229303933 := by
  have hcover : classesWith (fun P => Group.rank P = 5 ∧
      Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧ ¬ frattini P ≤ center P ∧
      ¬ RankFiveMixedAbelianFrattiniIndexFour P) 256 ⊆
      classesWith RankFiveMixedAbelianFrattiniIndexTwo 256 := by
    rintro _ ⟨P, ⟨hP, hr, hK, hnc, hno⟩, rfl⟩
    rcases rank_five_mixed_abelian_frattini_noncentral_index P hP hr hK hnc with h | h
    · exact ⟨P, ⟨hP, h⟩, rfl⟩
    · exact (hno h).elim
  have h := (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    order256_rank_five_mixed_abelian_frattini_index_two_classes_le
  exact order256_rank_five_restricted_le_of_mixed_frattini
    (fun P => ¬ RankFiveMixedAbelianFrattiniIndexFour P) _ h

private theorem reduced_order768_kernel_classes_le (d : Fin 10) :
    gWith (reducedOrder768KernelFamily d) 256 ≤ reducedOrder768KernelCap d := by
  induction d using Fin.lastCases with
  | last => exact order256_rank_five_mixed_abelian_frattini_index_four_classes_le
  | cast d =>
    simp only [reducedOrder768KernelFamily, reducedOrder768KernelCap, Fin.lastCases_castSucc]
    by_cases hd : d = 5
    · subst d
      exact order256_rank_five_without_mixed_index_four_le
    · have hcap : (if d = 5 then 1229303933 else order256RankCap d) = order256RankCap d := by
        simp [hd]
      rw [hcap]
      have hsub : classesWith
          (fun P => Group.rank P = d.val ∧ ¬ RankFiveMixedAbelianFrattiniIndexFour P) 256 ⊆
          classesWith (fun P => Group.rank P = d.val) 256 :=
        Set.image_mono (fun _ h => ⟨h.1, h.2.1⟩)
      exact (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans (order256_rank_le_cap d)

private theorem reduced_order768_kernel_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 2 ^ 8) :
    ∃ d, reducedOrder768KernelFamily d P := by
  by_cases h : RankFiveMixedAbelianFrattiniIndexFour P
  · exact ⟨Fin.last 9, h⟩
  · let d : Fin 9 := ⟨Group.rank P, Nat.lt_succ_of_le (rank_le_of_card_two_pow P hP)⟩
    refine ⟨d.castSucc, ?_⟩
    simp only [reducedOrder768KernelFamily, Fin.lastCases_castSucc]
    exact ⟨rfl, h⟩

/-- At most 7,707,705,501 groups have a normal Sylow two subgroup and a
nonnormal Sylow three subgroup. -/
theorem order768_normal_sylow_two_reduced_classes_le :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 768 ≤ 7707705501 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := normal_sylow_two_nonnormal_three_classes_le_of_kernel_representatives 8
    reducedOrder768KernelFamily reducedOrder768ActionCap reduced_order768_kernel_cover (by
      intro d P hP hd
      let S : Sylow 3 (MulAut P) := default
      let : Finite (MulAut P) :=
        Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
      let : Finite (Subgroup S.toSubgroup) :=
        Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup))
          SetLike.coe_injective
      let C := CyclicPrime 3
      have hC : Nat.card C = 3 := by simp [C]
      obtain ⟨ψ, hψ⟩ := exists_nontrivial_prime_action_representatives_in_sylow hC S
      let A := {H : Subgroup S.toSubgroup // Nat.card H = 3}
      refine ⟨A, inferInstance, ψ, ?_, hψ⟩
      have hcount : 2 * Nat.card A + 1 ≤ Nat.card S :=
        three_subgroups_card_bound (G := S.toSubgroup)
      induction d using Fin.lastCases with
      | last =>
        change RankFiveMixedAbelianFrattiniIndexFour P at hd
        change Nat.card A ≤ 1
        have hsize := card_sylow_three_mulAut_rank_five_mixed_index_four_le
          (IsPGroup.of_card hP) hd.1 hd.2.1 hd.2.2 S
        omega
      | cast d =>
        simp only [reducedOrder768KernelFamily, Fin.lastCases_castSucc] at hd
        simp only [reducedOrder768ActionCap, Fin.lastCases_castSucc]
        rw [← hd.1]
        have hdiv := card_sylow_three_mulAut_dvd_three_pow_frattini (IsPGroup.of_card hP) S
        have hsize := Nat.le_of_dvd (by positivity) hdiv
        unfold order768ThreeActionCap
        omega)
  calc
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 768 ≤
        ∑ d : Fin 10, reducedOrder768ActionCap d * gWith (reducedOrder768KernelFamily d) 256 := h
    _ ≤ ∑ d : Fin 10, reducedOrder768ActionCap d * reducedOrder768KernelCap d :=
      sum_le_sum (fun d _ => Nat.mul_le_mul_left _ (reduced_order768_kernel_classes_le d))
    _ = _ := by decide +kernel

/-- At most 26,909,237,439 group isomorphism classes have order 768. -/
theorem g_order768_le_reduced : g 768 ≤ 26909237439 :=
  g_order768_le_of_normal_two_count order768_normal_sylow_two_reduced_classes_le

/-- info: 'Erdos1160.g_order768_le_reduced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_order768_le_reduced

end Erdos1160
