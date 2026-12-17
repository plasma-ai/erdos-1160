module

public import Erdos1160.Definitions
import Erdos1160.OrderTwoHundredSixteenKlein
import Erdos1160.OrderTwoHundredSixteenNineKernel
import Erdos1160.OrderTwoHundredSixteenNormal
import Erdos1160.OrderTwoHundredSixteenNormalTwo
import Erdos1160.OrderTwoHundredSixteenPrimeKernel
import Erdos1160.OrderTwoHundredSixteenStructure

/-!
# An upper bound for the number of groups of order 216

The normal Sylow families and the three split families cover all groups
of this order.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- At most 14,147 isomorphism classes of groups have order 216. -/
theorem g_two_hundred_sixteen_le : g 216 ≤ 14147 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨MC, _, modelC, hMC, hCovC⟩ := exists_order_three_complement_seventy_two_models
  obtain ⟨MD, _, modelD, hMD, hCovD⟩ := exists_order_nine_complement_twenty_four_normal_two_models
  let A := classesWith HasNormalOrderTwentySeven 216
  let B := classesWith HasNormalSylowTwo 216
  let C := Set.range (cls ∘ modelC)
  let D := Set.range (cls ∘ modelD)
  let E := classesWith HasKleinFourSemidirectFiftyFour 216
  have hCover : cls '' {G : FiniteGrp.{0} | Nat.card G = 216} ⊆ A ∪ (B ∪ (C ∪ (D ∪ E))) := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hN : HasNormalOrderTwentySeven G
    · exact Or.inl ⟨G, ⟨hG, hN⟩, rfl⟩
    rcases order_two_hundred_sixteen_nonnormal_three_cases hG hN with
      ⟨R, hRnorm, hRcard⟩ | ⟨K, Q, hKcard, hQcard, φ, ⟨e⟩⟩ |
        ⟨K, Q, hKcard, hQcard, hQnormal, φ, ⟨e⟩⟩ | ⟨Q, hQcard, φ, e⟩
    · have hIndex : R.index = 27 := by
        have hMul := R.card_mul_index
        rw [hRcard, hG] at hMul
        omega
      have hR : IsPGroup 2 R := IsPGroup.of_card (n := 3) hRcard
      exact Or.inr (Or.inl ⟨G, ⟨hG, hR.toSylow (by rw [hIndex]; decide), hRnorm⟩, rfl⟩)
    · obtain ⟨i, ⟨f⟩⟩ := hCovC K Q hKcard hQcard φ
      exact Or.inr (Or.inr (Or.inl ⟨i, ((cls_eq_iff G _).mpr ⟨e.trans f⟩).symm⟩))
    · obtain ⟨i, ⟨f⟩⟩ := hCovD K Q hKcard hQcard hQnormal φ
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ((cls_eq_iff G _).mpr ⟨e.trans f⟩).symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, φ, e⟩, rfl⟩)))
  have hA : A.ncard ≤ 6272 := g_two_hundred_sixteen_normal_three_le
  have hB : B.ncard ≤ 675 := g_two_hundred_sixteen_normal_sylow_two_le
  have hC : C.ncard ≤ 2328 :=
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hMC
  have hD : D.ncard ≤ 1632 :=
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hMD
  have hE : E.ncard ≤ 3240 := g_two_hundred_sixteen_klein_semidirect_le
  have hFin : (A ∪ (B ∪ (C ∪ (D ∪ E)))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((Set.finite_range _).union ((Set.finite_range _).union (classesWith_finite _ _))))
  have hUnion₁ := Set.ncard_union_le D E
  have hUnion₂ := Set.ncard_union_le C (D ∪ E)
  have hUnion₃ := Set.ncard_union_le B (C ∪ (D ∪ E))
  have hUnion₄ := Set.ncard_union_le A (B ∪ (C ∪ (D ∪ E)))
  exact (Set.ncard_le_ncard hCover hFin).trans (by omega)

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_sixteen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_sixteen_le
