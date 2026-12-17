module

public import Erdos1160.OrderTwentyFour

import Erdos1160.OrderEightBinaryMarked
import Erdos1160.OrderNinetySixNormalTwo

/-!
# A shorter cover at order 24

The marked complement chart counts the normal Sylow-three case. A normal
Sylow two-subgroup in the other case has a nontrivial action of order three.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem normal_two_nonnormal_three_twenty_four_le_five :
    gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 24 ≤ 5 := by
  have hbound := normal_sylow_two_nonnormal_three_classes_le_of_weighted_representatives
    3 1 0 (fun _ => False) ?_
  · exact (show gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 24 ≤ g 8 by
      simpa only [one_mul, zero_mul, add_zero, Nat.reducePow, Nat.reduceMul] using hbound).trans g_eight_le_five
  · intro P hP
    let orderThreePrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let S : Sylow 3 (MulAut P) := default
    let : Finite (MulAut P) := Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
    let : Finite (Subgroup S.toSubgroup) :=
      Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup)) SetLike.coe_injective
    let C := CyclicPrime 3
    have hC : Nat.card C = 3 := by simp [C]
    obtain ⟨ψ, hψ⟩ := exists_nontrivial_prime_action_representatives_in_sylow hC S
    let A := {H : Subgroup S.toSubgroup // Nat.card H = 3}
    refine ⟨A, inferInstance, ψ, ?_, hψ⟩
    have hcount : 2 * Nat.card A + 1 ≤ Nat.card S := three_subgroups_card_bound (G := S.toSubgroup)
    have hcard := card_three_automorphism_group_order_eight (A := S) S.isPGroup' hP
    simp only [ite_false, add_zero]
    omega

/-- The smaller normal Sylow-three cover and the nontrivial action bound give at most 18 classes. -/
theorem g_twenty_four_le_eighteen : g 24 ≤ 18 := by
  classical
  let orderTwoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let orderThreePrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let S := cls (FiniteGrp.of (Equiv.Perm (Fin 4)))
  let A := classesWith HasNormalThree 24
  let B := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 24
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 24} ⊆ A ∪ (B ∪ {S}) := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases h : HasNormalThree G
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    let P : Sylow 3 G := Classical.choice inferInstance
    have hcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 8)
        (by simpa using hG) (by decide)).1
    have hP : ¬ (P : Subgroup G).Normal := fun hN => h ⟨P, hN, by simpa using hcard⟩
    rcases order_twenty_four_of_nonnormal_three hG P hP with ⟨H, hH, hcard⟩ | he
    · have hpow : Nat.card H = 2 ^ (Nat.card G).factorization 2 := by
        rw [hG, hcard]
        decide +kernel
      exact Or.inr (Or.inl ⟨G, ⟨hG, ⟨Sylow.ofCard H hpow, hH⟩, h⟩, rfl⟩)
    · exact Or.inr (Or.inr ((cls_eq_iff G _).2 he))
  have hA : A.ncard ≤ 12 := normal_three_twenty_four_binary_classes_le
  have hB : B.ncard ≤ 5 := normal_two_nonnormal_three_twenty_four_le_five
  have hfin : (A ∪ (B ∪ {S})).Finite :=
    (classesWith_finite HasNormalThree 24).union ((classesWith_finite _ 24).union (Set.finite_singleton S))
  calc
    _ ≤ (A ∪ (B ∪ {S})).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ A.ncard + (B.ncard + 1) := (Set.ncard_union_le _ _).trans (by
      simpa only [Set.ncard_singleton] using Nat.add_le_add_left (Set.ncard_union_le B {S}) A.ncard)
    _ ≤ 18 := by omega

end Erdos1160

/-- info: 'Erdos1160.g_twenty_four_le_eighteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_twenty_four_le_eighteen
