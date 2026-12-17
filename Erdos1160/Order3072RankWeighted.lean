module

public import Erdos1160.Order1024RankFourFiveRankTwoCenterEightResidual
public import Erdos1160.Order3072DihedralLangCount
import all Erdos1160.Order1024RankBudget
import Erdos1160.Order1024RankFourSixteenTwoTwoCount
import Erdos1160.NormalThreeRankCount
import Erdos1160.NormalTwoRankCount
import Erdos1160.FrattiniSylowThree

/-!
# Rank-sensitive normal Sylow counts at order 3072
-/

@[expose] public section

set_option autoImplicit false

open Finset Subgroup SemidirectProduct

namespace Erdos1160

/-- The remaining model classes of order 1024 at a specified generator rank. -/
def Order1024UncountedRank (d : ℕ) (P : FiniteGrp.{0}) : Prop :=
  Order1024RankFourFiveRankTwoCenterEightResidual P ∧ Group.rank P = d

private theorem residual_rank {P : FiniteGrp.{0}}
    (h : Order1024RankFourFiveRankTwoCenterEightResidual P) :
    Group.rank P = 4 ∨ Group.rank P = 5 := h.1.1.1.1.1

private theorem covered_models_le :
    gWith (fun P => ¬ Order1024RankFourFiveRankTwoCenterEightResidual P) 1024 ≤ 57450575592237130 := by
  let F : Fin 10 → FiniteGrp.{0} → Prop := ![fun P => Group.rank P ≤ 3 ∨ 9 ≤ Group.rank P,
    fun P => frattini P ≤ center P, fun P => Group.rank P = 7 ∧ ¬ frattini P ≤ center P,
    fun P => Group.rank P = 8 ∧ ¬ frattini P ≤ center P, NoncentralFrattiniRank 6,
    RankFiveCyclicThirtyTwoNoncentralFrattini, RankFiveMixedThirtyTwoNoncentralFrattini,
    RankFourSixteenTwoTwoNoncentralFrattini, RankFiveNonabelianSmallCenterFrattini,
    RankFiveRankTwoCenterEightFrattini]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 1024)
    (P := fun P => ¬ Order1024RankFourFiveRankTwoCenterEightResidual P) (by
      intro P _ hP
      by_cases ho : Group.rank P ≤ 3 ∨ 9 ≤ Group.rank P
      · exact ⟨0, ho⟩
      by_cases hc : frattini P ≤ center P
      · exact ⟨1, hc⟩
      by_cases h7 : Group.rank P = 7
      · exact ⟨2, h7, hc⟩
      by_cases h8 : Group.rank P = 8
      · exact ⟨3, h8, hc⟩
      by_cases h6 : Group.rank P = 6
      · exact ⟨4, h6, hc⟩
      have hr : Group.rank P = 4 ∨ Group.rank P = 5 := by omega
      by_cases ha : RankFiveCyclicThirtyTwoNoncentralFrattini P
      · exact ⟨5, ha⟩
      by_cases hb : RankFiveMixedThirtyTwoNoncentralFrattini P
      · exact ⟨6, hb⟩
      by_cases hd : RankFourSixteenTwoTwoNoncentralFrattini P
      · exact ⟨7, hd⟩
      by_cases he : RankFiveNonabelianSmallCenterFrattini P
      · exact ⟨8, he⟩
      by_cases hf : RankFiveRankTwoCenterEightFrattini P
      · exact ⟨9, hf⟩
      exact (hP ⟨⟨⟨⟨⟨hr, hc, ha⟩, hb⟩, hd⟩, he⟩, hf⟩).elim)
  simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, add_zero] at h
  have h₀ := order1024_outer_rank_classes_le
  have h₁ := order1024_central_frattini_classes_le
  have h₂ := order1024_rank_seven_noncentral_classes_le
  have h₃ := order1024_rank_eight_noncentral_frattini_classes_le
  have h₄ := order1024_rank_six_noncentral_frattini_le
  have h₅ := order1024_rank_five_cyclic_noncentral_frattini_le
  have h₆ := order1024_rank_five_mixed_thirty_two_noncentral_frattini_le
  have h₇ := order1024_rank_four_sixteenTwoTwo_noncentral_frattini_le
  have h₈ := order1024_rank_five_nonabelian_small_center_frattini_le
  have h₉ := order1024_rankFiveRankTwoCenterEight_le
  omega

private theorem sum_order1024_rank_strata_le (K : FiniteGrp.{0} → Prop) :
    ∑ d : Fin 11, gWith (fun P => K P ∧ Group.rank P = d.val) 1024 ≤ gWith K 1024 := by
  let B := classesWith K 1024
  let F (d : Fin 11) := classesWith (fun P => K P ∧ Group.rank P = d.val) 1024
  let : Finite B := (classesWith_finite K 1024).to_subtype
  let : ∀ d : Fin 11, Finite (F d) := fun d =>
    (classesWith_finite (fun P => K P ∧ Group.rank P = d.val) 1024).to_subtype
  let enc (d : Fin 11) (s : F d) : B :=
    ⟨s.val, by
      obtain ⟨P, ⟨hP, hK, _⟩, hcls⟩ := s.property
      exact ⟨P, ⟨hP, hK⟩, hcls⟩⟩
  let f (q : Σ d : Fin 11, F d) := enc q.1 q.2
  have hinj : Function.Injective f := by
    rintro ⟨d, s⟩ ⟨e, t⟩ h
    have hc : s.val = t.val := congrArg Subtype.val h
    obtain ⟨P, ⟨_, _, hd⟩, hP⟩ := s.property
    obtain ⟨Q, ⟨_, _, he⟩, hQ⟩ := t.property
    obtain ⟨u⟩ := (cls_eq_iff P Q).mp (hP.trans (hc.trans hQ.symm))
    have hde : d = e := Fin.ext (hd.symm.trans ((Group.rank_congr u).trans he))
    subst e
    congr 1
    exact Subtype.ext hc
  have h := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_sigma] at h
  simpa only [F, B, gWith, Nat.card_coe_set_eq] using h

private def actionCount (d : ℕ) : ℕ := if d = 4 ∨ d = 5 then 4 else 364

private theorem nontrivial_actions_le :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 3072 ≤
      ∑ d : Fin 11, actionCount d.val * gWith (fun P => Group.rank P = d.val) 1024 := by
  classical
  apply normal_sylow_two_nonnormal_three_classes_le_of_rank_representatives 10 actionCount
  intro P hP
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let S : Sylow 3 (MulAut P) := default
  let : Finite (MulAut P) := Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) := Finite.of_injective
    (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup)) SetLike.coe_injective
  let A := {H : Subgroup S.toSubgroup // Nat.card H = 3}
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_prime_action_representatives_in_sylow
    (show Nat.card (CyclicPrime 3) = 3 by simp [CyclicPrime]) S
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount : 2 * Nat.card A + 1 ≤ Nat.card S := three_subgroups_card_bound (G := S.toSubgroup)
  have hs := Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini (IsPGroup.of_card hP) S)
  have hr := rank_le_of_card_two_pow P hP
  generalize hd : Group.rank P = d at hs hr ⊢
  have hbudget : 3 ^ (d / 2 + (d / 2).factorial.factorization 3) ≤ 2 * actionCount d + 1 := by
    interval_cases d <;> decide +kernel
  omega

private theorem residual_count_eq_zero {d : ℕ} (h4 : d ≠ 4) (h5 : d ≠ 5) :
    gWith (Order1024UncountedRank d) 1024 = 0 := by
  have he : classesWith (Order1024UncountedRank d) 1024 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨P, ⟨_, hR, hr⟩, _⟩
    rcases residual_rank hR with h | h <;> omega
  simp [gWith, he]

private theorem normal_sylow_rank_weighted_le :
    gWith HasNormalThree 3072 + gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 3072 ≤
      1388 * 57450575592237130 + (20 * gWith (Order1024UncountedRank 4) 1024 +
        36 * gWith (Order1024UncountedRank 5) 1024) := by
  classical
  let C (d : Fin 11) := gWith (fun P => ¬ Order1024RankFourFiveRankTwoCenterEightResidual P ∧
    Group.rank P = d.val) 1024
  let R (d : Fin 11) := gWith (Order1024UncountedRank d.val) 1024
  let W (d : Fin 11) := 2 ^ d.val + actionCount d.val
  have hrow (d : Fin 11) : gWith (fun P => Group.rank P = d.val) 1024 ≤ C d + R d := by
    let F : Fin 2 → FiniteGrp.{0} → Prop := ![fun P => ¬ Order1024RankFourFiveRankTwoCenterEightResidual P ∧
      Group.rank P = d.val, Order1024UncountedRank d.val]
    have h := Higman.gWith_le_sum_of_order_cover F (n := 1024) (P := fun P => Group.rank P = d.val) (by
      intro P _ hr
      by_cases hp : Order1024RankFourFiveRankTwoCenterEightResidual P
      · exact ⟨1, hp, hr⟩
      · exact ⟨0, hp, hr⟩)
    exact h.trans_eq (Fin.sum_univ_two _)
  have hweight (d : Fin 11) : W d ≤ 1388 := by fin_cases d <;> decide +kernel
  have huncovered : ∑ d : Fin 11, W d * R d = 20 * R 4 + 36 * R 5 := by
    have heq (d : Fin 11) : W d * R d = (if d = 4 then 20 * R 4 else 0) +
        (if d = 5 then 36 * R 5 else 0) := by
      by_cases h4 : d = 4
      · subst d
        simp [W, actionCount]
      by_cases h5 : d = 5
      · subst d
        simp [W, actionCount]
      have hz := residual_count_eq_zero (d := d.val) (fun h => h4 (Fin.ext h)) (fun h => h5 (Fin.ext h))
      simp [R, hz, h4, h5]
    simp_rw [heq]
    simp [sum_add_distrib]
  have hnormal := Nat.add_le_add (normal_three_two_power_classes_le_sum_rank 10) nontrivial_actions_le
  refine hnormal.trans ?_
  rw [← sum_add_distrib]
  calc
    _ = ∑ d : Fin 11, W d * gWith (fun P => Group.rank P = d.val) 1024 := by
      apply sum_congr rfl
      intro d _
      exact (Nat.add_mul _ _ _).symm
    _ ≤ ∑ d : Fin 11, (1388 * C d + W d * R d) := sum_le_sum fun d _ =>
      (Nat.mul_le_mul_left _ (hrow d)).trans (by rw [Nat.mul_add]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hweight d)) _)
    _ = 1388 * (∑ d : Fin 11, C d) + (20 * R 4 + 36 * R 5) := by rw [sum_add_distrib, ← mul_sum, huncovered]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _
      ((sum_order1024_rank_strata_le _).trans covered_models_le)) _

/-- The mixed Sylow cases and rank-weighted normal cases bound all classes at order 3072. -/
theorem order3072_le_two_pow67_of_weighted_residual
    (h : 20 * gWith (Order1024UncountedRank 4) 1024 +
      36 * gWith (Order1024UncountedRank 5) 1024 ≤ 36040959558165941960) :
    g 3072 ≤ 2 ^ 67 := by
  let F : Fin 4 → FiniteGrp.{0} → Prop := ![HasNormalThree,
    fun P => HasNormalSylowTwo P ∧ ¬ HasNormalThree P,
    ExtensionOfKernelOrder 128 (Equiv.Perm (Fin 4)),
    fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 512 ∧ HasAtMostFixedDihedralRotation N 32 E]
  have hd {P : FiniteGrp.{0}} {c : ℕ} (hc : c ≤ 32) (hD : HasDihedralKernel512RotationFixed c P) : F 3 P := by
    obtain ⟨N, hN, S, u, hu⟩ := hD
    exact ⟨N, hN, S, u, hu.le.trans hc⟩
  have htotal := Higman.gWith_le_sum_of_order_cover F (n := 3072) (P := fun _ => True) (by
    intro P hp _
    by_cases h3 : HasNormalThree P
    · exact ⟨0, h3⟩
    by_cases h2 : HasNormalSylowTwo P
    · exact ⟨1, h2, h3⟩
    rcases order3072_mixed_sylow_cases P hp h2 h3 with h | h | h | h
    · exact ⟨2, h⟩
    · exact ⟨3, hd (by decide) h⟩
    · exact ⟨3, hd (by decide) h⟩
    · exact ⟨3, hd (by decide) h⟩)
  have hg : g 3072 = gWith (fun _ => True) 3072 := by simp [g, gWith]
  rw [hg]
  refine htotal.trans ?_
  simp only [F, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, add_zero]
  have hn := normal_sylow_rank_weighted_le
  have hs := gWith_order3072_symmetric_four_le
  have hdih := gWith_order3072_dihedral_le
  omega

/-- A single bound on the residual also suffices when both ranks are charged at the larger weight. -/
theorem order1024_weighted_residual_le_of_count
    (h : gWith Order1024RankFourFiveRankTwoCenterEightResidual 1024 ≤ 1001137765504609498) :
    20 * gWith (Order1024UncountedRank 4) 1024 + 36 * gWith (Order1024UncountedRank 5) 1024 ≤
      36040959558165941960 := by
  let R (d : Fin 11) := gWith (Order1024UncountedRank d.val) 1024
  have hle : ∑ d ∈ ({4, 5} : Finset (Fin 11)), R d ≤ ∑ d : Fin 11, R d :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_insert (by decide), sum_singleton] at hle
  have hsum : ∑ d : Fin 11, R d ≤ gWith Order1024RankFourFiveRankTwoCenterEightResidual 1024 :=
    sum_order1024_rank_strata_le _
  have hpair : gWith (Order1024UncountedRank 4) 1024 + gWith (Order1024UncountedRank 5) 1024 ≤
      1001137765504609498 := hle.trans (hsum.trans h)
  omega

end Erdos1160

/-- info: 'Erdos1160.order3072_le_two_pow67_of_weighted_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3072_le_two_pow67_of_weighted_residual
