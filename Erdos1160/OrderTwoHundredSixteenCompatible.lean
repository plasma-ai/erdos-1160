module

public import Erdos1160.Definitions
import Erdos1160.OrderTwoHundredSixteenKleinCharacterSigns
import Erdos1160.OrderTwoHundredSixteenNineKernelCompatible
import Erdos1160.OrderTwoHundredSixteenNormalOrbits
import Erdos1160.OrderTwoHundredSixteenNormalTwo
import Erdos1160.OrderTwoHundredSixteenPrimeKernelSharp
import Erdos1160.OrderTwoHundredSixteenStructure

/-!
# An upper bound for the number of groups of order 216

The normal Sylow families and the three split families cover all groups
of this order.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem no_normal_three_quotient_of_split {G K Q : Type} [Group G] [Finite G]
    [Group K] [Group Q] [Finite Q] {n : ℕ} (hn : 0 < n)
    (hG : Nat.card G = 216) (hQ : Nat.card Q = n * 8)
    (hN : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27)
    {φ : Q →* MulAut K} (e : G ≃* K ⋊[φ] Q) :
    ¬ ∃ A : Subgroup Q, A.Normal ∧ Nat.card A = n := by
  rintro ⟨A, hAn, hA⟩
  let π : G →* Q := SemidirectProduct.rightHom.comp e.toMonoidHom
  let B := A.comap π
  have hπ : Function.Surjective π := SemidirectProduct.rightHom_surjective.comp e.surjective
  have hindex : B.index = 8 := by
    have hi := A.card_mul_index
    rw [hA, hQ] at hi
    exact (A.index_comap_of_surjective hπ).trans (Nat.eq_of_mul_eq_mul_left hn hi)
  have hB := B.card_mul_index
  rw [hindex, hG] at hB
  exact hN ⟨B, hAn.comap π, by omega⟩

/-- At most 2,212 isomorphism classes of groups have order 216. -/
theorem g_two_hundred_sixteen_le_2212 : g 216 ≤ 2212 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨MC, _, modelC, hMC, hCovC⟩ := exists_order_three_nonnormal_complement_seventy_two_models
  obtain ⟨MD, _, modelD, hMD, hCovD⟩ := exists_order_nine_complement_twenty_four_nonnormal_three_models_101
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
    · have hQn := no_normal_three_quotient_of_split (n := 9) (by decide) hG hQcard hN e
      obtain ⟨i, ⟨f⟩⟩ := hCovC K Q hKcard hQcard hQn φ
      exact Or.inr (Or.inr (Or.inl ⟨i, ((cls_eq_iff G _).mpr ⟨e.trans f⟩).symm⟩))
    · have hQn := no_normal_three_quotient_of_split (n := 3) (by decide) hG hQcard hN e
      obtain ⟨i, ⟨f⟩⟩ := hCovD K Q hKcard hQcard hQnormal hQn φ
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, ((cls_eq_iff G _).mpr ⟨e.trans f⟩).symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨G, ⟨hG, FiniteGrp.of Q, hQcard, φ, e⟩, rfl⟩)))
  have hA : A.ncard ≤ 532 := g_two_hundred_sixteen_normal_three_le_532
  have hB : B.ncard ≤ 675 := g_two_hundred_sixteen_normal_sylow_two_le
  have hC : C.ncard ≤ 64 :=
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hMC
  have hD : D.ncard ≤ 101 :=
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hMD
  have hE : E.ncard ≤ 840 := g_two_hundred_sixteen_klein_semidirect_le_840
  have hFin : (A ∪ (B ∪ (C ∪ (D ∪ E)))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((Set.finite_range _).union ((Set.finite_range _).union (classesWith_finite _ _))))
  have hUnion₁ := Set.ncard_union_le D E
  have hUnion₂ := Set.ncard_union_le C (D ∪ E)
  have hUnion₃ := Set.ncard_union_le B (C ∪ (D ∪ E))
  have hUnion₄ := Set.ncard_union_le A (B ∪ (C ∪ (D ∪ E)))
  exact (Set.ncard_le_ncard hCover hFin).trans (by omega)

end Erdos1160

/-- info: 'Erdos1160.g_two_hundred_sixteen_le_2212' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_hundred_sixteen_le_2212
