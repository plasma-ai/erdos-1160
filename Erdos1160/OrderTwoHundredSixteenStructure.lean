module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
import Erdos1160.OrderTwoHundredSixteenAlternating
import Erdos1160.OrderTwoHundredSixteenSylow
import Erdos1160.OrderTwoHundredSixteenSymmetric

/-!
# The nonnormal Sylow three families at order two hundred sixteen
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- When the Sylow three subgroup is nonnormal, the Sylow action gives either
an alternating quotient or a symmetric quotient, yielding four split families. -/
theorem order_two_hundred_sixteen_nonnormal_three_cases {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 216) (hN : ¬ ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27) :
    (∃ R : Subgroup G, R.Normal ∧ Nat.card R = 8) ∨
      (∃ D Q : Subgroup G, Nat.card D = 3 ∧ Nat.card Q = 72 ∧
        ∃ φ : Q →* MulAut D, Nonempty (G ≃* D ⋊[φ] Q)) ∨
      (∃ D Q : Subgroup G, Nat.card D = 9 ∧ Nat.card Q = 24 ∧
        (∃ R : Subgroup Q, R.Normal ∧ Nat.card R = 8) ∧
        ∃ φ : Q →* MulAut D, Nonempty (G ≃* D ⋊[φ] Q)) ∨
      (∃ Q : Subgroup G, Nat.card Q = 54 ∧
        ∃ φ : Q →* MulAut (Multiplicative (ZMod 2 × ZMod 2)),
          Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2) ⋊[φ] Q)) := by
  rcases order_two_hundred_sixteen_sylow_three_action hG hN with ⟨f, hf, hK⟩ | ⟨f, hf, hK⟩
  · rcases order_two_hundred_sixteen_alternating_cases hG f hf hK with hR | hD | hE
    · exact Or.inl hR
    · exact Or.inr (Or.inl hD)
    · exact Or.inr (Or.inr (Or.inl hE))
  · exact Or.inr (Or.inr (Or.inr
      (order_two_hundred_sixteen_split_over_four_of_symmetric_quotient hG f hf hK)))

end Erdos1160

/-- info: 'Erdos1160.order_two_hundred_sixteen_nonnormal_three_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_two_hundred_sixteen_nonnormal_three_cases
