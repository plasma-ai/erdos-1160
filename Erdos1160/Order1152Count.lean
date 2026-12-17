module

public import Erdos1160.Definitions

import Erdos1160.Order1152MixedCoreCounts
import Erdos1160.Order1152NormalNine
import Erdos1160.Order1152NormalThree
import Erdos1160.Order1152NormalTwo

/-!
# An upper bound for the number of groups of order 1152
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 12,711,350,332,128 isomorphism classes of groups of order 1152. -/
theorem g_order1152_le : g 1152 ≤ 12711350332128 := by
  let A := classesWith HasNormalSylowTwo 1152
  let B := classesWith (HasNormalPrime 3) 1152
  let C := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 1152
  let D := classesWith (Order1152CoreCase 1) 1152
  let E := classesWith (Order1152CoreCase 2) 1152
  let F := classesWith (Order1152CoreCase 3) 1152
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1152} ⊆ A ∪ (B ∪ (C ∪ (D ∪ (E ∪ F)))) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order1152_normal_cases G hG with h | h | h | ⟨b, hb1, hb3, hb⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · interval_cases b
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, hb⟩, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, hb⟩, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, hb⟩, rfl⟩))))
  have hfin : (A ∪ (B ∪ (C ∪ (D ∪ (E ∪ F))))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _)))))
  have hA : A.ncard ≤ 2150538336 := order1152_normal_two_le
  have hB : B.ncard ≤ 2195109504 := order1152_normal_three_le
  have hC : C.ncard ≤ 2749605353472 := order1152_normal_nine_le
  have hD : D.ncard ≤ 1951798394880 := order1152_core_one_le
  have hE : E.ncard ≤ 7610145177600 := order1152_core_two_le
  have hF : F.ncard ≤ 395455758336 := order1152_core_three_le
  have hEF := Set.ncard_union_le E F
  have hDEF := Set.ncard_union_le D (E ∪ F)
  have hCDEF := Set.ncard_union_le C (D ∪ (E ∪ F))
  have hBCDEF := Set.ncard_union_le B (C ∪ (D ∪ (E ∪ F)))
  have hABCDEF := Set.ncard_union_le A (B ∪ (C ∪ (D ∪ (E ∪ F))))
  exact (Set.ncard_le_ncard hcover hfin).trans (by omega)

theorem g_order1152_le_two_pow44 : g 1152 ≤ 2 ^ 44 :=
  g_order1152_le.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.g_order1152_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1152_le
