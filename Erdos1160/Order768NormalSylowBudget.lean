module

public import Erdos1160.NormalThreeRankCount
public import Erdos1160.NormalTwoRankCount
public import Erdos1160.Order256RankBudget

import all Erdos1160.Order256RankBudget
import Erdos1160.FrattiniSylowThree
import Erdos1160.PrimeActionConjugacy
import Erdos1160.PrimeSubgroupCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# Normal Sylow families at order 768

The order-256 group counts are weighted by generator rank. For a normal
Sylow three subgroup, the mixed rank-five complements use their marked count.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private def order256RankCap : Fin 9 → ℕ :=
  ![0, 1, 8830976, 7327744, 433061888, 1497739389, 19340686, 512, 1]

private theorem order256_rank_zero_le :
    gWith (fun P => Group.rank P = 0) 256 ≤ 0 := by
  have hemp : {P : FiniteGrp.{0} | Nat.card P = 256 ∧ Group.rank P = 0} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro P ⟨hP, hrank⟩
    have hsmall := Finite.card_le_one_iff_subsingleton.mpr (Group.rank_eq_zero_iff.mp hrank)
    omega
  rw [gWith, hemp, Set.image_empty, Set.ncard_empty]

private theorem order256_rank_one_le :
    gWith (fun P => Group.rank P = 1) 256 ≤ 1 := by
  have hsub : classesWith (fun P => Group.rank P = 1) 256 ⊆
      classesWith (fun P => Group.rank P ≤ 1) 256 :=
    Set.image_mono (fun _ h => ⟨h.1, h.2.le⟩)
  exact (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans rank_at_most_one_order256_le

private theorem order256_rank_six_le :
    gWith (fun P => Group.rank P = 6) 256 ≤ 19340686 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun P => Group.rank P = 6 ∧ frattini P ≤ center P,
      fun P => Group.rank P = 6 ∧ ¬ frattini P ≤ center P]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 256) (P := fun P => Group.rank P = 6) (by
    intro P _ hP
    by_cases hc : frattini P ≤ center P
    · exact ⟨0, hP, hc⟩
    · exact ⟨1, hP, hc⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans ((Nat.add_le_add order256_rank_six_central_frattini_le
    order256_rank_six_noncentral_frattini_classes_le).trans_eq (by decide +kernel))

private theorem order256_rank_le_cap (d : Fin 9) :
    gWith (fun P => Group.rank P = d.val) 256 ≤ order256RankCap d := by
  fin_cases d
  · exact order256_rank_zero_le
  · exact order256_rank_one_le
  · exact order256_rank_two_classes_le
  · exact order256_rank_three_le
  · exact order256_rank_four_le
  · exact (order256_rank_five_le_of_mixed_frattini _
      order256_rank_five_mixed_abelian_noncentral_frattini_le).trans_eq (by decide +kernel)
  · exact order256_rank_six_le
  · exact g_two_fifty_six_rank_seven_le_five_hundred_twelve
  · exact g_two_fifty_six_rank_eight_le_one

private def order256RankWithoutMixedCap (d : Fin 9) : ℕ :=
  if d = 5 then 88453245 else order256RankCap d

private theorem order256_rank_without_mixed_le_cap (d : Fin 9) :
    gWith (fun P => Group.rank P = d.val ∧ ¬ RankFiveMixedNoncentralFrattini P) 256 ≤
      order256RankWithoutMixedCap d := by
  by_cases hd : d = 5
  · subst d
    exact order256_rank_five_without_mixed_frattini_le
  · have hsub : classesWith (fun P => Group.rank P = d.val ∧ ¬ RankFiveMixedNoncentralFrattini P) 256 ⊆
        classesWith (fun P => Group.rank P = d.val) 256 :=
      Set.image_mono (fun _ h => ⟨h.1, h.2.1⟩)
    have hcap : order256RankWithoutMixedCap d = order256RankCap d := by
      simp [order256RankWithoutMixedCap, hd]
    rw [hcap]
    exact (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans (order256_rank_le_cap d)

private theorem order768_normal_three_without_mixed_complement_classes_le :
    gWith (HasNormalThreeWithComplement (fun P => ¬ RankFiveMixedNoncentralFrattini P)) 768 ≤
      11091309602 := by
  calc
    _ ≤ ∑ d : Fin 9, 2 ^ d.val *
        gWith (fun P => Group.rank P = d.val ∧ ¬ RankFiveMixedNoncentralFrattini P) 256 :=
      normal_three_two_power_classes_le_sum_rank_of_complements 8 _
    _ ≤ ∑ d : Fin 9, 2 ^ d.val * order256RankWithoutMixedCap d :=
      sum_le_sum (fun d _ => Nat.mul_le_mul_left _ (order256_rank_without_mixed_le_cap d))
    _ = _ := by decide +kernel

/-- The normal Sylow-three group count using a marked bound for the mixed
rank-five complements. -/
theorem order768_normal_three_classes_le
    (hmixed : gWith (HasNormalThreeWithComplement RankFiveMixedNoncentralFrattini) 768 ≤ 4764729344) :
    gWith HasNormalThree 768 ≤ 15856038946 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![HasNormalThreeWithComplement (fun P => ¬ RankFiveMixedNoncentralFrattini P),
      HasNormalThreeWithComplement RankFiveMixedNoncentralFrattini]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 768) (P := HasNormalThree) (by
    intro G hG hthree
    obtain ⟨N, P, hNnormal, hN, hcomp, _⟩ := hasNormalThree_with_complement (a := 8) hG hthree
    by_cases hP : RankFiveMixedNoncentralFrattini (FiniteGrp.of P)
    · exact ⟨1, N, P, hNnormal, hN, hcomp, hP⟩
    · exact ⟨0, N, P, hNnormal, hN, hcomp, hP⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add order768_normal_three_without_mixed_complement_classes_le hmixed)

private def order768ThreeActionCap (d : ℕ) : ℕ :=
  (3 ^ (d / 2 + (d / 2).factorial.factorization 3) - 1) / 2

/-- The normal Sylow-two family with a nonnormal Sylow three subgroup. -/
theorem order768_normal_sylow_two_nonnormal_three_classes_le :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 768 ≤ 8513011869 := by
  classical
  have h := normal_sylow_two_nonnormal_three_classes_le_of_rank_representatives
    8 order768ThreeActionCap (by
      intro P hP
      let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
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
      have hdiv := card_sylow_three_mulAut_dvd_three_pow_frattini (IsPGroup.of_card hP) S
      have hsize := Nat.le_of_dvd (by positivity) hdiv
      unfold order768ThreeActionCap
      omega)
  calc
    _ ≤ ∑ d : Fin 9, order768ThreeActionCap d.val *
        gWith (fun P => Group.rank P = d.val) 256 := h
    _ ≤ ∑ d : Fin 9, order768ThreeActionCap d.val * order256RankCap d :=
      sum_le_sum (fun d _ => Nat.mul_le_mul_left _ (order256_rank_le_cap d))
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order768_normal_three_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order768_normal_three_classes_le

/-- info: 'Erdos1160.order768_normal_sylow_two_nonnormal_three_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order768_normal_sylow_two_nonnormal_three_classes_le
