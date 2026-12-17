module

public import Erdos1160.NormalThreeRankCount
public import Erdos1160.NormalTwoRankCount

import Erdos1160.FrattiniSylowThree
import Erdos1160.OrderSixtyFourRankFiveCount
import Erdos1160.PrimeActionConjugacy
import Erdos1160.PrimeSubgroupCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# The rank budget for groups of order one hundred ninety-two

The normal Sylow families are bounded by weighted counts of groups of
order sixty-four. The remaining classes have both Sylow subgroups nonnormal.
-/

@[expose] public section

open CategoryTheory Finset SemidirectProduct

namespace Erdos1160

/-- The number of order-sixty-four group classes of generator rank `d`. -/
noncomputable abbrev orderSixtyFourRankCount (d : ℕ) : ℕ :=
  gWith (fun P => Group.rank P = d) 64

/-- A group of order sixty-four has positive generator rank. -/
theorem order_sixty_four_rank_zero_eq_zero : orderSixtyFourRankCount 0 = 0 := by
  have hset : {P : FiniteGrp.{0} | Nat.card P = 64 ∧ Group.rank P = 0} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro P hP
    have hsize : Nat.card P ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr (Group.rank_eq_zero_iff.mp hP.2)
    exact (by decide : ¬ 64 ≤ 1) (hP.1 ▸ hsize)
  rw [orderSixtyFourRankCount, gWith, hset, Set.image_empty, Set.ncard_empty]

/-- The cyclic group accounts for the rank-one class of order sixty-four. -/
theorem order_sixty_four_rank_one_le_one : orderSixtyFourRankCount 1 ≤ 1 := by
  let K := FiniteGrp.of (Multiplicative (ZMod 64))
  let : IsCyclic K := inferInstanceAs (IsCyclic (Multiplicative (ZMod 64)))
  have hK : Nat.card K = 64 := by
    change Nat.card (Multiplicative (ZMod 64)) = 64
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcover : classesWith (fun P => Group.rank P = 1) 64 ⊆ {cls K} := by
    rintro _ ⟨P, ⟨hP, hrank⟩, rfl⟩
    obtain ⟨s, hs, hgen⟩ := Group.rank_spec P
    rw [hrank] at hs
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hs
    let : IsCyclic P := isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨x, by simpa only [Subgroup.zpowers_eq_closure, Finset.coe_singleton] using hgen⟩
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff P K).mpr ⟨mulEquivOfCyclicCardEq (hP.trans hK.symm)⟩)
  exact (Set.ncard_le_ncard hcover (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- The elementary abelian group accounts for the rank-six class of order sixty-four. -/
theorem order_sixty_four_rank_six_le_one : orderSixtyFourRankCount 6 ≤ 1 := by
  let K := FiniteGrp.of (Multiplicative (Fin 6 → ZMod 2))
  have hcover : classesWith (fun P => Group.rank P = 6) 64 ⊆ {cls K} := by
    rintro _ ⟨P, ⟨hP, hrank⟩, rfl⟩
    have hP₂ : IsPGroup 2 P := IsPGroup.of_card (n := 6) hP
    obtain ⟨e⟩ := frattini_binary_coordinates hP₂
    have hsize : Nat.card P = Nat.card (P ⧸ frattini P) := by
      rw [card_frattini_quotient_two_pow_rank hP₂, hrank, hP]
      rfl
    let q := QuotientGroup.mk' (frattini P)
    have hbij : Function.Bijective q :=
      (Nat.bijective_iff_surjective_and_card q).mpr ⟨QuotientGroup.mk'_surjective _, hsize⟩
    rw [hrank] at e
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff P K).mpr ⟨(MulEquiv.ofBijective q hbij).trans e⟩)
  exact (Set.ncard_le_ncard hcover (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

/-- The three-part of the binary general linear group bounds the number
of nontrivial action representatives for a kernel of generator rank `d`. -/
private def nontrivialThreeActionsAtRank (d : ℕ) : ℕ :=
  (3 ^ (d / 2 + (d / 2).factorial.factorization 3) - 1) / 2

/-- The normal Sylow-two family with a nonnormal Sylow three subgroup is
bounded by the order-sixty-four ranked kernel counts. -/
theorem normal_sylow_two_nonnormal_three_one_hundred_ninety_two_classes_le :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤
      ∑ d : Fin 7, (![0, 0, 1, 1, 4, 4, 40] : Fin 7 → ℕ) d * orderSixtyFourRankCount d := by
  classical
  have h := normal_sylow_two_nonnormal_three_classes_le_of_rank_representatives
    6 nontrivialThreeActionsAtRank ?_
  · change gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤
      ∑ d : Fin 7, nontrivialThreeActionsAtRank d * orderSixtyFourRankCount d at h
    refine h.trans_eq (Finset.sum_congr rfl fun d _ => ?_)
    have hd : nontrivialThreeActionsAtRank d.val = (![0, 0, 1, 1, 4, 4, 40] : Fin 7 → ℕ) d := by
      fin_cases d <;> decide +kernel
    rw [hd]
  · intro P hP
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
    unfold nontrivialThreeActionsAtRank
    omega

/-- Under the stated order-sixty-four rank caps, the two normal Sylow
families together contain at most 10576 classes of order one hundred ninety-two. -/
theorem normal_sylow_one_hundred_ninety_two_classes_le
    (hR : ∀ d : Fin 7,
      orderSixtyFourRankCount d ≤ (![0, 1, 205, 717, 137, 7, 1] : Fin 7 → ℕ) d) :
    gWith HasNormalThree 192 + gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤
      10576 := by
  have hthree : gWith HasNormalThree 192 ≤
      ∑ d : Fin 7, 2 ^ d.val * orderSixtyFourRankCount d :=
    normal_three_two_power_classes_le_sum_rank 6
  have htwo := normal_sylow_two_nonnormal_three_one_hundred_ninety_two_classes_le
  let caps : Fin 7 → ℕ := ![0, 1, 205, 717, 137, 7, 1]
  let weights : Fin 7 → ℕ := ![0, 0, 1, 1, 4, 4, 40]
  calc
    _ ≤ (∑ d : Fin 7, 2 ^ d.val * caps d) + ∑ d : Fin 7, weights d * caps d :=
      Nat.add_le_add
        (hthree.trans (Finset.sum_le_sum fun d _ => Nat.mul_le_mul_left _ (hR d)))
        (htwo.trans (Finset.sum_le_sum fun d _ => Nat.mul_le_mul_left _ (hR d)))
    _ = 10576 := by decide +kernel

/-- The rank caps and a bound of 10364 on the classes with both Sylow
subgroups nonnormal imply the order-one-hundred-ninety-two target. -/
theorem g_one_hundred_ninety_two_le_of_rank_caps
    (hR : ∀ d : Fin 7,
      orderSixtyFourRankCount d ≤ (![0, 1, 205, 717, 137, 7, 1] : Fin 7 → ℕ) d)
    (hM : gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤ 10364) :
    g 192 ≤ 20940 := by
  classical
  let A := classesWith HasNormalThree 192
  let B := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192
  let C := classesWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 192} ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hthree : HasNormalThree G
    · exact Or.inl (Or.inl ⟨G, ⟨hG, hthree⟩, rfl⟩)
    · by_cases htwo : HasNormalSylowTwo G
      · exact Or.inl (Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩)
      · exact Or.inr ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩
  have hfin : ((A ∪ B) ∪ C).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  calc
    g 192 ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ A.ncard + B.ncard + C.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 10576 + 10364 := Nat.add_le_add (normal_sylow_one_hundred_ninety_two_classes_le hR) hM
    _ = 20940 := rfl

/-- The extreme rank bounds reduce the order-one-hundred-ninety-two
target to ranks two through four and the mixed Sylow count. -/
theorem g_one_hundred_ninety_two_le_of_middle_rank_caps
    (h2 : orderSixtyFourRankCount 2 ≤ 205) (h3 : orderSixtyFourRankCount 3 ≤ 717)
    (h4 : orderSixtyFourRankCount 4 ≤ 137)
    (hM : gWith (fun G => ¬ HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 192 ≤ 10364) :
    g 192 ≤ 20940 := by
  refine g_one_hundred_ninety_two_le_of_rank_caps ?_ hM
  intro d
  fin_cases d
  · exact order_sixty_four_rank_zero_eq_zero.le
  · exact order_sixty_four_rank_one_le_one
  · exact h2
  · exact h3
  · exact h4
  · exact g_sixty_four_rank_five_le_seven
  · exact order_sixty_four_rank_six_le_one

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_ninety_two_le_of_rank_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_ninety_two_le_of_rank_caps

/-- info: 'Erdos1160.g_one_hundred_ninety_two_le_of_middle_rank_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_ninety_two_le_of_middle_rank_caps
