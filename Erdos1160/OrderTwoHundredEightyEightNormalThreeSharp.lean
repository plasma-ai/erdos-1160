module

public import Erdos1160.NormalPrime

import all Erdos1160.OrderTwoHundredEightyEightNormalThree
import Erdos1160.RestrictedQuotientExtensionCount
import Erdos1160.OrderThirtyTwoRootMerge

/-!
# Using the sharper order-96 quotient count at order 288
-/

@[expose] public section

namespace Erdos1160

/-- At most 29,664 groups of order 288 have a normal subgroup of order three. -/
theorem gWith_normal_three_two_hundred_eighty_eight_le_29664 :
    gWith HasNormalThree 288 ≤ 29664 := by
  let R (E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 96 ∧
    True ∧ ExtensionOfKernelOrder 3 Q E
  have hcover : classesWith HasNormalThree 288 ⊆ classesWith R 288 := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (G ⧸ N) = 96 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    refine ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial, ?_⟩, rfl⟩
    exact hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
    3 96 96 (fun Q hQ _ => order_three_extensions_over_ninety_six_le Q hQ)
  have hg : gWith (fun _ => True) 96 = g 96 := by simp [gWith, g]
  rw [hg] at h
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (h.trans (Nat.mul_le_mul_right 96 g_ninety_six_le_three_hundred_nine))

/--
info: 'Erdos1160.gWith_normal_three_two_hundred_eighty_eight_le_29664' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_three_two_hundred_eighty_eight_le_29664

end Erdos1160
