module

public import Erdos1160.Classes
import Erdos1160.OrderEighteenKleinActions
import Erdos1160.OrderSeventyTwoNonnormalThree
import Erdos1160.OrderSeventyTwoNormalTwo

/-!
# Counting groups of order seventy-two with a nonnormal Sylow three subgroup

The Sylow action gives three families. There are at most sixty groups with
normal Sylow two, at most 132 semidirect products with a normal Klein four
subgroup, and one direct product of the symmetric and alternating groups.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Equiv

namespace Erdos1160

/-- At most 193 isomorphism classes of groups of order seventy-two
have a nonnormal Sylow three subgroup. -/
theorem g_seventy_two_nonnormal_three_le_one_hundred_ninety_three :
    gWith (fun G : FiniteGrp.{0} => ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 72 ≤ 193 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨M, hMfinite, model, hMcard, hmodel⟩ := exists_order_eighteen_klein_action_models
  let D := FiniteGrp.of (Perm (Fin 3) × alternatingGroup (Fin 4))
  let A := classesWith HasNormalSylowTwo 72
  let B := ({cls D} : Set _)
  let C := Set.range (cls ∘ model)
  let P (G : FiniteGrp.{0}) : Prop := ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9
  have hcover : classesWith P 72 ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨G, ⟨hG, hP⟩, rfl⟩
    rcases order_seventy_two_nonnormal_three_cases hG hP with
      ⟨R, hRnorm, hRcard⟩ | hD | ⟨Q, hQcard, φ, ⟨e⟩⟩
    · have hIndex : R.index = 9 := by
        have hMul := R.card_mul_index
        rw [hRcard, hG] at hMul
        omega
      have hR : IsPGroup 2 R := IsPGroup.of_card (n := 3) hRcard
      exact Or.inl ⟨G, ⟨hG, hR.toSylow (by rw [hIndex]; decide), hRnorm⟩, rfl⟩
    · exact Or.inr (Or.inl ((cls_eq_iff G D).mpr hD))
    · obtain ⟨i, ⟨f⟩⟩ := hmodel Q hQcard φ
      exact Or.inr (Or.inr ⟨i, ((cls_eq_iff G (model i)).mpr ⟨e.trans f⟩).symm⟩)
  have hA : A.ncard ≤ 60 := g_seventy_two_normal_sylow_two_le_sixty
  have hB : B.ncard = 1 := Set.ncard_singleton _
  have hC : C.ncard ≤ 132 :=
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hMcard
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite HasNormalSylowTwo 72).union
        ((Set.finite_singleton _).union (Set.finite_range _)))
    _ ≤ A.ncard + (B ∪ C).ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + (B.ncard + C.ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 193 := by omega

/-- info: 'Erdos1160.g_seventy_two_nonnormal_three_le_one_hundred_ninety_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_seventy_two_nonnormal_three_le_one_hundred_ninety_three

end Erdos1160
