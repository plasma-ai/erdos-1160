module

public import Erdos1160.Definitions

import Erdos1160.OrderTwoHundredEightyEightElementaryKernel
import Erdos1160.OrderTwoHundredEightyEightNormalNineSharp
import Erdos1160.OrderTwoHundredEightyEightNormalThreeSharp
import Erdos1160.OrderTwoHundredEightyEightNormalTwo
import Erdos1160.OrderTwoHundredEightyEightSylow

/-!
# The group count at order 288 with sharper odd-kernel counts
-/

@[expose] public section

namespace Erdos1160

/-- At most 564,702 isomorphism classes of groups have order 288. -/
theorem g_two_hundred_eighty_eight_le_564702 : g 288 ≤ 564702 := by
  let A := classesWith HasNormalSylowTwo 288
  let B := classesWith HasNormalThree 288
  let C := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 288
  let D := classesWith (fun G : FiniteGrp.{0} => ∃ K : Subgroup G, ∃ _ : K.Normal,
    Nonempty (K ≃* Multiplicative (Fin 4 → ZMod 2)) ∧ Nat.card (G ⧸ K) = 18) 288
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 288} ⊆ A ∪ (B ∪ (C ∪ D)) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_two_hundred_eighty_eight_normal_cases G hG with h | h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))
  have hfin : (A ∪ (B ∪ (C ∪ D))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union (classesWith_finite _ _)))
  have hA : A.ncard ≤ 15390 := normal_sylow_two_two_hundred_eighty_eight_classes_le
  have hB : B.ncard ≤ 29664 := gWith_normal_three_two_hundred_eighty_eight_le_29664
  have hC : C.ncard ≤ 104928 := gWith_normal_nine_two_hundred_eighty_eight_le_104928
  have hD : D.ncard ≤ 414720 := gWith_order_two_hundred_eighty_eight_elementary_kernel_le
  have hCD := Set.ncard_union_le C D
  have hBCD := Set.ncard_union_le B (C ∪ D)
  have hABCD := Set.ncard_union_le A (B ∪ (C ∪ D))
  exact (Set.ncard_le_ncard hcover hfin).trans (by omega)

/-- info: 'Erdos1160.g_two_hundred_eighty_eight_le_564702' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_two_hundred_eighty_eight_le_564702

end Erdos1160
