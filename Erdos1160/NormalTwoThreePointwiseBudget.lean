module

public import Erdos1160.NormalThreeReplacementCount
public import Erdos1160.NormalTwoRankCount

import Erdos1160.FrattiniSylowThree
import Erdos1160.PrimeActionConjugacy
import Erdos1160.PrimeSubgroupCount

/-!
# The nontrivial action budget for a normal Sylow two-subgroup

The Frattini quotient gives an upper bound on the order of a Sylow three
subgroup of the automorphism group. Only its order-three subgroups give
actions with a nonnormal Sylow three-subgroup.
-/

@[expose] public section

open Finset SemidirectProduct

namespace Erdos1160

/-- The Frattini bound for nontrivial order-three action representatives. -/
def normalTwoThreeActionWeight (d : ℕ) : ℕ :=
  (3 ^ (d / 2 + (d / 2).factorial.factorization 3) - 1) / 2

private theorem nontrivial_three_representatives_le_rank (P : FiniteGrp.{0})
    (hP : IsPGroup 2 P) :
    ∃ A : Type, ∃ _ : Finite A,
      ∃ ψ : A → (Multiplicative (ZMod 3) →* MulAut P),
        Nat.card A ≤ normalTwoThreeActionWeight (Group.rank P) ∧
          ∀ φ : Multiplicative (ZMod 3) →* MulAut P, φ ≠ 1 → ∃ i,
            Nonempty (P ⋊[φ] Multiplicative (ZMod 3) ≃* P ⋊[ψ i] Multiplicative (ZMod 3)) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S : Sylow 3 (MulAut P) := default
  let : Finite (MulAut P) :=
    Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) :=
    Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup))
      SetLike.coe_injective
  have hC : Nat.card (Multiplicative (ZMod 3)) = 3 := by simp
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_prime_action_representatives_in_sylow hC S
  let A := {H : Subgroup S.toSubgroup // Nat.card H = 3}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount : 2 * Nat.card A + 1 ≤ Nat.card S :=
    three_subgroups_card_bound (G := S.toSubgroup)
  have hsize := Nat.le_of_dvd (by positivity)
    (card_sylow_three_mulAut_dvd_three_pow_frattini hP S)
  unfold normalTwoThreeActionWeight
  omega

/-- Count the normal Sylow-two branch by the ranks of its binary kernels. -/
theorem normal_two_nonnormal_three_le_rank_weight_sum (a : ℕ) :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) (3 * 2 ^ a) ≤
      ∑ d : Fin (a + 1), normalTwoThreeActionWeight d.val *
        gWith (fun P => Group.rank P = d.val) (2 ^ a) :=
  normal_sylow_two_nonnormal_three_classes_le_of_rank_representatives a
    normalTwoThreeActionWeight (fun P hP => nontrivial_three_representatives_le_rank P
      (IsPGroup.of_card hP))

private theorem normalTwoThreeActionWeight_mono : Monotone normalTwoThreeActionWeight := by
  intro d e hde
  have hhalf : d / 2 ≤ e / 2 := Nat.div_le_div_right hde
  have hval := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
    (Nat.factorial_dvd_factorial hhalf) 3
  unfold normalTwoThreeActionWeight
  exact Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.add_le_add hhalf hval)) 1)

/-- Dropping the rank stratification still gives a smaller uniform action
factor than counting all elements of the automorphism Sylow subgroup. -/
theorem normal_two_nonnormal_three_le_action_weight (a : ℕ) :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) (3 * 2 ^ a) ≤
      normalTwoThreeActionWeight a * g (2 ^ a) := by
  classical
  have h := normal_sylow_two_nonnormal_three_classes_le_of_kernel_representatives a
    (fun (_ : Unit) (_ : FiniteGrp.{0}) => True) (fun _ => normalTwoThreeActionWeight a)
    (fun _ _ => ⟨(), trivial⟩) (fun _ P hP _ => ?_)
  · simpa [g, gWith] using h
  · obtain ⟨A, hA, ψ, hsize, hψ⟩ :=
      nontrivial_three_representatives_le_rank P (IsPGroup.of_card hP)
    have hdiv := (frattini P).card_quotient_dvd_card
    rw [card_frattini_quotient_two_pow_rank (IsPGroup.of_card hP), hP] at hdiv
    have hrank := (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hdiv
    exact ⟨A, hA, ψ, hsize.trans (normalTwoThreeActionWeight_mono hrank), hψ⟩

private theorem nonnormal_three_le_rank_weight_and_mixed (a : ℕ) :
    gWith (fun G => ¬ HasNormalThree G) (3 * 2 ^ a) ≤
      (∑ d : Fin (a + 1), normalTwoThreeActionWeight d.val *
        gWith (fun P => Group.rank P = d.val) (2 ^ a)) +
      gWith (fun G => ¬ HasNormalThree G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ a) := by
  let n := 3 * 2 ^ a
  let A (G : FiniteGrp.{0}) := HasNormalSylowTwo G ∧ ¬ HasNormalThree G
  let B (G : FiniteGrp.{0}) := ¬ HasNormalThree G ∧ ¬ HasNormalSylowTwo G
  have hcover : classesWith (fun G => ¬ HasNormalThree G) n ⊆
      classesWith A n ∪ classesWith B n := by
    rintro _ ⟨G, ⟨hG, hthree⟩, rfl⟩
    by_cases htwo : HasNormalSylowTwo G
    · exact Or.inl ⟨G, ⟨hG, htwo, hthree⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hthree, htwo⟩, rfl⟩
  have hsplit : gWith (fun G => ¬ HasNormalThree G) n ≤ gWith A n + gWith B n :=
    (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
      (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)
  exact hsplit.trans (Nat.add_le_add_right (normal_two_nonnormal_three_le_rank_weight_sum a) _)

/-- An allowance for the rank-weighted normal Sylow-two classes and the
groups with neither Sylow subgroup normal suffices after the cyclic
order-four replacement. -/
theorem g_three_mul_two_pow_le_of_rank_weight_and_mixed_budget (a : ℕ)
    (hbudget : 2 ^ (3 * a + 1) * g (2 ^ a) +
      (∑ d : Fin (a + 2), normalTwoThreeActionWeight d.val *
        gWith (fun P => Group.rank P = d.val) (2 ^ (a + 1))) +
      gWith (fun G => ¬ HasNormalThree G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ (a + 1)) ≤
        gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (a + 3))) :
    g (3 * 2 ^ (a + 1)) ≤ g (2 ^ (a + 3)) := by
  apply g_three_mul_two_pow_le_of_cyclic_four_replacement_budget a
  rw [Nat.add_assoc] at hbudget
  exact (Nat.add_le_add_left (nonnormal_three_le_rank_weight_and_mixed (a + 1)) _).trans hbudget

/-- The same comparison with the smaller exceptional term from the split
according to the position of the lift square. -/
theorem g_three_mul_two_pow_le_of_refined_rank_weight_and_mixed_budget (a : ℕ)
    (hbudget : (2 ^ (2 * (a + 1) + 1) * g (2 ^ (a + 1)) + 2 ^ (2 * a + 1) * g (2 ^ a)) +
      (∑ d : Fin (a + 3), normalTwoThreeActionWeight d.val *
        gWith (fun P => Group.rank P = d.val) (2 ^ (a + 2))) +
      gWith (fun G => ¬ HasNormalThree G ∧ ¬ HasNormalSylowTwo G) (3 * 2 ^ (a + 2)) ≤
        gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (a + 4))) :
    g (3 * 2 ^ (a + 2)) ≤ g (2 ^ (a + 4)) := by
  apply g_three_mul_two_pow_le_of_refined_cyclic_four_replacement_budget a
  rw [Nat.add_assoc] at hbudget
  exact (Nat.add_le_add_left (nonnormal_three_le_rank_weight_and_mixed (a + 2)) _).trans hbudget

end Erdos1160

/-- info: 'Erdos1160.normal_two_nonnormal_three_le_rank_weight_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_two_nonnormal_three_le_rank_weight_sum

/-- info: 'Erdos1160.normal_two_nonnormal_three_le_action_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_two_nonnormal_three_le_action_weight

/-- info: 'Erdos1160.g_three_mul_two_pow_le_of_rank_weight_and_mixed_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_mul_two_pow_le_of_rank_weight_and_mixed_budget

/-- info: 'Erdos1160.g_three_mul_two_pow_le_of_refined_rank_weight_and_mixed_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_mul_two_pow_le_of_refined_rank_weight_and_mixed_budget
