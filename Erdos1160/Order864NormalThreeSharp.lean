module

public import Erdos1160.OrderTwoHundredEightyEightSylow

import Erdos1160.OrderFourHundredThirtyTwoNineQuotient
import Erdos1160.OrderFourHundredThirtyTwoRelatorSign
import Erdos1160.OrderTwoHundredEightyEightElementaryKernelSharp
import Erdos1160.OrderTwoHundredEightyEightNormalNineSharp
import Erdos1160.OrderTwoHundredEightyEightNormalThreeSharp
import Erdos1160.OrderTwoHundredEightyEightNormalTwo
import Erdos1160.RestrictedQuotientExtensionCount

/-!
# Cyclic order-three kernels at order 864

The four quotient families at order 288 give separate bounds. The normal
Sylow three family needs fewer extension codes.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- At most 47,448,864 groups of order 864 have a normal subgroup of order three. -/
theorem gWith_order864_normal_three_le_47448864 : gWith HasNormalThree 864 ≤ 47448864 := by
  let Nine (Q : FiniteGrp.{0}) := ∃ P : Subgroup Q, P.Normal ∧ Nat.card P = 9
  let Binary (Q : FiniteGrp.{0}) := ∃ K : Subgroup Q, ∃ _ : K.Normal,
    Nonempty (K ≃* Multiplicative (Fin 4 → ZMod 2)) ∧ Nat.card (Q ⧸ K) = 18
  let Y (P : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) :=
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 288 ∧ P Q ∧ ExtensionOfKernelOrder 3 Q E
  let A := classesWith (Y HasNormalSylowTwo) 864
  let B := classesWith (Y HasNormalThree) 864
  let C := classesWith (Y Nine) 864
  let D := classesWith (Y Binary) 864
  have hcover : classesWith HasNormalThree 864 ⊆ A ∪ (B ∪ (C ∪ D)) := by
    rintro _ ⟨E, ⟨hE, N, hn, hN⟩, rfl⟩
    let : N.Normal := hn
    let Q := FiniteGrp.of (E ⧸ N)
    have hQ : Nat.card Q = 288 := by
      change Nat.card (E ⧸ N) = 288
      rw [← N.index_eq_card, N.index_eq_card_div, hE, hN]
    have hS : ExtensionOfKernelOrder 3 Q E :=
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)
    rcases order_two_hundred_eighty_eight_normal_cases Q hQ with h | h | h | h
    · exact Or.inl ⟨E, ⟨hE, Q, hQ, h, hS⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨E, ⟨hE, Q, hQ, h, hS⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨E, ⟨hE, Q, hQ, h, hS⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨E, ⟨hE, Q, hQ, h, hS⟩, rfl⟩))
  have hsign (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 288) :
      gWith (ExtensionOfKernelOrder 3 Q) 864 ≤ 448 :=
    order_three_extensions_of_sylow_three_card_nine_le Q (m := 32) hQ (by decide)
  have hNine (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 288) (h : Nine Q) :
      gWith (ExtensionOfKernelOrder 3 Q) 864 ≤ 59 := by
    obtain ⟨P, hn, hP⟩ := h
    let : P.Normal := hn
    exact order_three_extensions_of_normal_nine_quotient_le_add Q (m := 32) hQ (by decide) P hP
  have hA : A.ncard ≤ 6894720 :=
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le HasNormalSylowTwo 3 288 448
      (fun Q hQ _ => hsign Q hQ)).trans
      (Nat.mul_le_mul_right 448 normal_sylow_two_two_hundred_eighty_eight_classes_le)
  have hB : B.ncard ≤ 13289472 :=
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le HasNormalThree 3 288 448
      (fun Q hQ _ => hsign Q hQ)).trans
      (Nat.mul_le_mul_right 448 gWith_normal_three_two_hundred_eighty_eight_le_29664)
  have hC : C.ncard ≤ 6190752 :=
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le Nine 3 288 59 hNine).trans
      (Nat.mul_le_mul_right 59 gWith_normal_nine_two_hundred_eighty_eight_le_104928)
  have hD : D.ncard ≤ 21073920 :=
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le Binary 3 288 448
      (fun Q hQ _ => hsign Q hQ)).trans
      (Nat.mul_le_mul_right 448 gWith_order_two_hundred_eighty_eight_elementary_kernel_le_47040)
  have hfin : (A ∪ (B ∪ (C ∪ D))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union (classesWith_finite _ _)))
  calc
    _ ≤ (A ∪ (B ∪ (C ∪ D))).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ A.ncard + (B.ncard + (C.ncard + D.ncard)) :=
      (Set.ncard_union_le A (B ∪ (C ∪ D))).trans
        (Nat.add_le_add_left ((Set.ncard_union_le B (C ∪ D)).trans
          (Nat.add_le_add_left (Set.ncard_union_le C D) B.ncard)) A.ncard)
    _ ≤ _ := Nat.add_le_add hA (Nat.add_le_add hB (Nat.add_le_add hC hD))

end Erdos1160

/-- info: 'Erdos1160.gWith_order864_normal_three_le_47448864' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order864_normal_three_le_47448864
