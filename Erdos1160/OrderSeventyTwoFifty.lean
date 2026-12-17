module

public import Erdos1160.Classes
import Erdos1160.OrderEighteenSurjectiveKleinActions
import Erdos1160.OrderSeventyTwoNonnormalSurjective
import Erdos1160.OrderSeventyTwoNormalSharp
import Erdos1160.OrderSeventyTwoNormalTwoNonnormalThree

/-!
# An upper bound for the number of groups of order seventy-two
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Equiv

namespace Erdos1160

/-- At most 8 isomorphism classes of groups of order seventy-two
have a nonnormal Sylow three subgroup. -/
theorem g_seventy_two_nonnormal_three_le_eight :
    gWith (fun G : FiniteGrp.{0} => ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 72 ≤ 8 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨model, hmodel⟩ := exists_order_eighteen_surjective_klein_models
  let D := FiniteGrp.of (Perm (Fin 3) × alternatingGroup (Fin 4))
  let B := ({cls D} : Set _)
  let C := Set.range (cls ∘ model)
  let P (G : FiniteGrp.{0}) : Prop := ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  let A := classesWith (fun G => HasNormalSylowTwo G ∧ P G) 72
  have hcover : classesWith P 72 ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨G, ⟨hG, hP⟩, rfl⟩
    rcases order_seventy_two_nonnormal_three_surjective_cases hG hP with
      ⟨R, hRnorm, hRcard⟩ | hD | ⟨Q, hQcard, φ, hφ, ⟨e⟩⟩
    · have hIndex : R.index = 9 := by
        have hMul := R.card_mul_index
        rw [hRcard, hG] at hMul
        omega
      have hR : IsPGroup 2 R := IsPGroup.of_card (n := 3) hRcard
      exact Or.inl ⟨G, ⟨hG, ⟨hR.toSylow (by rw [hIndex]; decide), hRnorm⟩, hP⟩, rfl⟩
    · exact Or.inr (Or.inl ((cls_eq_iff G D).mpr hD))
    · obtain ⟨i, ⟨f⟩⟩ := hmodel Q hQcard φ hφ
      exact Or.inr (Or.inr ⟨i, ((cls_eq_iff G (model i)).mpr ⟨e.trans f⟩).symm⟩)
  have hA : A.ncard ≤ 4 := g_seventy_two_normal_sylow_two_nonnormal_three_le_four
  have hB : B.ncard = 1 := Set.ncard_singleton _
  have hmodels : Nat.card (Unit ⊕ Bool) = 3 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have hC : C.ncard ≤ 3 :=
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hmodels.le
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ 72).union
        ((Set.finite_singleton _).union (Set.finite_range _)))
    _ ≤ A.ncard + (B ∪ C).ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + (B.ncard + C.ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 8 := by omega

/-- info: 'Erdos1160.g_seventy_two_nonnormal_three_le_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_seventy_two_nonnormal_three_le_eight

/-- At most 50 isomorphism classes of groups have order seventy-two. -/
theorem g_seventy_two_le_fifty : g 72 ≤ 50 := by
  let P (G : FiniteGrp.{0}) : Prop := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hunion : {G : FiniteGrp.{0} | Nat.card G = 72} =
      {G : FiniteGrp.{0} | Nat.card G = 72 ∧ P G} ∪
        {G : FiniteGrp.{0} | Nat.card G = 72 ∧ ¬ P G} := by
    ext G
    by_cases h : P G <;> simp [h]
  rw [g, hunion, Set.image_union]
  exact (Set.ncard_union_le _ _).trans
    (Nat.add_le_add gWith_normal_nine_seventy_two_le_forty_two
      g_seventy_two_nonnormal_three_le_eight)

/-- info: 'Erdos1160.g_seventy_two_le_fifty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_seventy_two_le_fifty

end Erdos1160
